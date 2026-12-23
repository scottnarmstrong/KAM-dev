# Kepler-47 companion figure

## The geometry

**Question.** How can Kepler-47 look crowded during a transit and still have three planets that always stay in separate radial bands?

The idea is to rotate the viewing direction while retaining the same date and the true three-dimensional radii from the instantaneous stellar centre of mass. This makes the loss of depth in projection apparent. A table alone hides the difference between projected and spatial distances. The reader can change date and compare the two projections to see which distances are preserved.

## Encoding

* The main plot gives a numerical illustration from actual mesh vertices, with no interpolated orbital phases. The default projection shows the published x,z coordinates. The sky projection shows x,y. Both axes have equal scale. Star and planet markers are symbolic. The central cross identifies the centre of mass of A and B. A magnified view lets the reader distinguish the stars at their physical separation.
* Each line is a projection of a sequence of samples. Each dot is a date chosen on a mesh of 1,024 ticks per Julian year. The sample in year 1 starts at BJD 2454965.000. The separate sample in year 250 starts exactly 249 Julian years later. Use the fixed mass fraction of B when subtracting the binary centre of mass.
* A common linear radial scale shows the two stars' inner region and the three validated radius intervals from the external 250-year calculation. The planetary radii are full spatial lengths in AU. A vertical tick for each planet shows the current numerical sample. Thin projected tracks are kept separate from these intervals because projected distances can drop below the lower limits.
* Bounds are checked as outward rational inequalities against the archived exact report. The diagram does not represent uncertainty in the observed parameters. Distances use AU and time uses days from the start of the selected year. The curves are numerical illustrations.

## Review

The export replays years 1 and 250 and matches the archived endpoints. It checks each radial sample and recomputes all four crossing counts for each of these years. The displayed positions use the published x,z,y order after restoring the sign of the third stored coordinate.

In the first browser check the nearly edge-on plot left the depth information implicit, the date wrapped at phone width, and a projected overlap hid star A. The added depth strip at high viewing angle shows the missing component directly. Take the coordinate z sin(angle) − y cos(angle), perpendicular to the projected coordinates, for both A and b. Its axis uses a separate scale in AU. A ring locates A when b nearly covers it. The shaded region next to zero in the radius plot now labels the stars.

Headless Chromium passed [the browser checks](review.cjs) at widths 340, 390, 1120 and 1210 pixels, using light and dark modes. All five objects and both magnified stars appear. The radial table stays fixed as the projection changes. Step controls stop at both endpoints. Alignment selects sample 281 of year 1 and sample 445 of year 250. Their projected A–b separations round to 0.0014 AU and 0.0012 AU, while their spatial separations round to 0.2756 AU and 0.2628 AU. These are minima over samples of the respective years. No continuous minimum or transit time follows from this display.
