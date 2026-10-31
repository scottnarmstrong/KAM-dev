/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Coeffs0
public import KAM.LG00Cert.Coeffs1
public import KAM.Certificate.Expr.Slp

/-!
# LG00 jet program, part 0 (generated)
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- Jet operations 0 to 199. -/
def lg00Ops0 : List SlpOp := [
  .const 0 0 0, .const (160000000 / 3 : ℚ) 0 0, .const 0 0 0, .const (8306681881 / 12500000000000 :
    ℚ) 0 0, .const (3 / 500 : ℚ) 0 0, .action 1, .const 1 0 0, .mul 4 5, .mul 4 6, .add 3 7, .const
    lgC0 0 0, .const lgC1 0 0, .char [0, 2], .const 0 2 1, .mul 13 12, .const (-4 : ℚ) 0 2, .mul 15
    12, .const 0 (-8 : ℚ) 3, .mul 17 12, .char [0, -2], .const 0 (-2 : ℚ) 1, .mul 20 19, .const (-4
    : ℚ) 0 2, .mul 22 19, .const 0 8 3, .mul 24 19, .const (1 / 2 : ℚ) 0 0, .mul 26 12, .mul 26 14,
    .mul 26 16, .mul 26 18, .const (1 / 2 : ℚ) 0 0, .mul 31 19, .mul 31 21, .mul 31 23, .mul 31 25,
    .add 27 32, .add 28 33, .add 29 34, .add 30 35, .mul 11 36, .mul 11 37, .mul 11 38, .mul 11 39,
    .add 10 40, .mul 9 44, .mul 9 41, .mul 8 44, .mul 9 42, .mul 8 41, .mul 8 41, .mul 9 43, .mul 8
    42, .mul 8 42, .mul 8 42, .add 2 45, .const (8306681881 / 12500000000000 : ℚ) 0 0, .const (3 /
    500 : ℚ) 0 0, .action 1, .const 1 0 0, .mul 57 58, .mul 57 59, .add 56 60, .const 1 0 0, .mul
    63 62, .mul 63 61, .mul 64 62, .mul 65 62, .mul 64 61, .add 67 68, .mul 65 61, .mul 65 61, .add
    70 71, .const lgC2 0 0, .const lgC3 0 0, .char [0, 2], .const 0 2 1, .mul 76 75, .const (-4 :
    ℚ) 0 2, .mul 78 75, .const 0 (-8 : ℚ) 3, .mul 80 75, .char [0, -2], .const 0 (-2 : ℚ) 1, .mul
    83 82, .const (-4 : ℚ) 0 2, .mul 85 82, .const 0 8 3, .mul 87 82, .const (1 / 2 : ℚ) 0 0, .mul
    89 75, .mul 89 77, .mul 89 79, .mul 89 81, .const (1 / 2 : ℚ) 0 0, .mul 94 82, .mul 94 84, .mul
    94 86, .mul 94 88, .add 90 95, .add 91 96, .add 92 97, .add 93 98, .mul 74 99, .mul 74 100,
    .mul 74 101, .mul 74 102, .add 73 103, .const lgC4 0 0, .char [0, 4], .const 0 4 1, .mul 110
    109, .const (-16 : ℚ) 0 2, .mul 112 109, .const 0 (-64 : ℚ) 3, .mul 114 109, .char [0, -4],
    .const 0 (-4 : ℚ) 1, .mul 117 116, .const (-16 : ℚ) 0 2, .mul 119 116, .const 0 64 3, .mul 121
    116, .const (1 / 2 : ℚ) 0 0, .mul 123 109, .mul 123 111, .mul 123 113, .mul 123 115, .const (1
    / 2 : ℚ) 0 0, .mul 128 116, .mul 128 118, .mul 128 120, .mul 128 122, .add 124 129, .add 125
    130, .add 126 131, .add 127 132, .mul 108 133, .mul 108 134, .mul 108 135, .mul 108 136, .add
    107 137, .add 104 138, .add 105 139, .add 106 140, .mul 66 141, .mul 66 142, .mul 69 141, .mul
    66 143, .mul 69 142, .mul 69 142, .mul 72 141, .mul 66 144, .mul 69 143, .mul 69 143, .mul 72
    142, .mul 69 143, .mul 72 142, .mul 72 142, .add 55 145, .add 46 146, .add 47 147, .add 48 148,
    .add 49 149, .add 50 150, .add 51 152, .add 52 153, .add 53 154, .add 54 156, .const
    (8306681881 / 12500000000000 : ℚ) 0 0, .const (3 / 500 : ℚ) 0 0, .action 1, .const 1 0 0, .mul
    170 171, .mul 170 172, .add 169 173, .const 1 0 0, .mul 176 175, .mul 176 174, .mul 177 175,
    .mul 178 175, .mul 177 174, .add 180 181, .mul 178 174, .mul 178 174, .add 183 184, .mul 179
    175, .mul 182 175, .mul 179 174, .add 187 188, .mul 185 175, .mul 182 174, .add 190 191, .mul
    182 174, .add 192 193, .mul 185 174, .mul 185 174, .add 195 196, .mul 185 174, .add 197 198]

/-- Jet operations 200 to 399. -/
def lg00Ops1 : List SlpOp := [
  .const lgC5 0 0, .const lgC6 0 0, .char [0, 2], .const 0 2 1, .mul 203 202, .const (-4 : ℚ) 0 2,
    .mul 205 202, .const 0 (-8 : ℚ) 3, .mul 207 202, .char [0, -2], .const 0 (-2 : ℚ) 1, .mul 210
    209, .const (-4 : ℚ) 0 2, .mul 212 209, .const 0 8 3, .mul 214 209, .const (1 / 2 : ℚ) 0 0,
    .mul 216 202, .mul 216 204, .mul 216 206, .mul 216 208, .const (1 / 2 : ℚ) 0 0, .mul 221 209,
    .mul 221 211, .mul 221 213, .mul 221 215, .add 217 222, .add 218 223, .add 219 224, .add 220
    225, .mul 201 226, .mul 201 227, .mul 201 228, .mul 201 229, .add 200 230, .const lgC7 0 0,
    .char [0, 4], .const 0 4 1, .mul 237 236, .const (-16 : ℚ) 0 2, .mul 239 236, .const 0 (-64 :
    ℚ) 3, .mul 241 236, .char [0, -4], .const 0 (-4 : ℚ) 1, .mul 244 243, .const (-16 : ℚ) 0 2,
    .mul 246 243, .const 0 64 3, .mul 248 243, .const (1 / 2 : ℚ) 0 0, .mul 250 236, .mul 250 238,
    .mul 250 240, .mul 250 242, .const (1 / 2 : ℚ) 0 0, .mul 255 243, .mul 255 245, .mul 255 247,
    .mul 255 249, .add 251 256, .add 252 257, .add 253 258, .add 254 259, .mul 235 260, .mul 235
    261, .mul 235 262, .mul 235 263, .add 234 264, .add 231 265, .add 232 266, .add 233 267, .const
    lgC8 0 0, .char [0, 6], .const 0 6 1, .mul 274 273, .const (-36 : ℚ) 0 2, .mul 276 273, .const
    0 (-216 : ℚ) 3, .mul 278 273, .char [0, -6], .const 0 (-6 : ℚ) 1, .mul 281 280, .const (-36 :
    ℚ) 0 2, .mul 283 280, .const 0 216 3, .mul 285 280, .const (1 / 2 : ℚ) 0 0, .mul 287 273, .mul
    287 275, .mul 287 277, .mul 287 279, .const (1 / 2 : ℚ) 0 0, .mul 292 280, .mul 292 282, .mul
    292 284, .mul 292 286, .add 288 293, .add 289 294, .add 290 295, .add 291 296, .mul 272 297,
    .mul 272 298, .mul 272 299, .mul 272 300, .add 268 301, .add 269 302, .add 270 303, .add 271
    304, .mul 186 305, .mul 186 306, .mul 189 305, .mul 186 307, .mul 189 306, .mul 189 306, .mul
    194 305, .mul 186 308, .mul 189 307, .mul 189 307, .mul 194 306, .mul 189 307, .mul 194 306,
    .mul 194 306, .mul 199 305, .add 159 309, .add 160 310, .add 161 311, .add 162 312, .add 163
    313, .add 164 314, .add 151 315, .add 165 316, .add 166 317, .add 167 318, .add 155 319, .add
    168 320, .add 157 321, .add 158 322, .const (64009 / 50000000 : ℚ) 0 0, .const (3 / 500 : ℚ) 0
    0, .action 0, .const 1 0 0, .mul 339 340, .mul 339 341, .add 338 342, .const lgC9 0 0, .const
    lgC10 0 0, .char [2, 0], .const 0 2 1, .mul 348 347, .const (-4 : ℚ) 0 2, .mul 350 347, .const
    0 (-8 : ℚ) 3, .mul 352 347, .char [-2, 0], .const 0 (-2 : ℚ) 1, .mul 355 354, .const (-4 : ℚ) 0
    2, .mul 357 354, .const 0 8 3, .mul 359 354, .const (1 / 2 : ℚ) 0 0, .mul 361 347, .mul 361
    349, .mul 361 351, .mul 361 353, .const (1 / 2 : ℚ) 0 0, .mul 366 354, .mul 366 356, .mul 366
    358, .mul 366 360, .add 362 367, .add 363 368, .add 364 369, .add 365 370, .mul 346 371, .mul
    346 372, .mul 346 373, .mul 346 374, .add 345 375, .mul 344 379, .mul 344 376, .mul 343 379,
    .mul 344 377, .mul 343 376, .mul 343 376, .mul 344 378, .mul 343 377, .mul 343 377, .mul 343
    377, .add 324 380, .const (64009 / 50000000 : ℚ) 0 0, .const (3 / 500 : ℚ) 0 0, .action 0,
    .const 1 0 0, .mul 392 393, .mul 392 394, .add 391 395, .const (8306681881 / 12500000000000 :
    ℚ) 0 0, .const (3 / 500 : ℚ) 0 0]

/-- Jet operations 400 to 599. -/
def lg00Ops2 : List SlpOp := [
  .action 1, .const 1 0 0, .mul 399 400, .mul 399 401, .add 398 402, .mul 397 404, .mul 396 404,
    .mul 397 403, .mul 396 403, .mul 396 403, .const lgC11 0 0, .const lgC12 0 0, .char [0, 2],
    .const 0 2 1, .mul 413 412, .const (-4 : ℚ) 0 2, .mul 415 412, .const 0 (-8 : ℚ) 3, .mul 417
    412, .char [0, -2], .const 0 (-2 : ℚ) 1, .mul 420 419, .const (-4 : ℚ) 0 2, .mul 422 419,
    .const 0 8 3, .mul 424 419, .const (1 / 2 : ℚ) 0 0, .mul 426 412, .mul 426 414, .mul 426 416,
    .mul 426 418, .const (1 / 2 : ℚ) 0 0, .mul 431 419, .mul 431 421, .mul 431 423, .mul 431 425,
    .add 427 432, .add 428 433, .add 429 434, .add 430 435, .mul 411 436, .mul 411 437, .mul 411
    438, .mul 411 439, .add 410 440, .const lgC13 0 0, .char [2, -2], .const 0 2 1, .mul 447 446,
    .const 0 (-2 : ℚ) 1, .mul 449 446, .const (-4 : ℚ) 0 2, .mul 451 446, .const 4 0 2, .mul 453
    446, .const 4 0 2, .mul 455 446, .const (-4 : ℚ) 0 2, .mul 457 446, .const 0 (-8 : ℚ) 3, .mul
    459 446, .const 0 8 3, .mul 461 446, .const 0 8 3, .mul 463 446, .const 0 (-8 : ℚ) 3, .mul 465
    446, .const 0 8 3, .mul 467 446, .const 0 (-8 : ℚ) 3, .mul 469 446, .const 0 (-8 : ℚ) 3, .mul
    471 446, .const 0 8 3, .mul 473 446, .char [-2, 2], .const 0 (-2 : ℚ) 1, .mul 476 475, .const 0
    2 1, .mul 478 475, .const (-4 : ℚ) 0 2, .mul 480 475, .const 4 0 2, .mul 482 475, .const 4 0 2,
    .mul 484 475, .const (-4 : ℚ) 0 2, .mul 486 475, .const 0 8 3, .mul 488 475, .const 0 (-8 : ℚ)
    3, .mul 490 475, .const 0 (-8 : ℚ) 3, .mul 492 475, .const 0 8 3, .mul 494 475, .const 0 (-8 :
    ℚ) 3, .mul 496 475, .const 0 8 3, .mul 498 475, .const 0 8 3, .mul 500 475, .const 0 (-8 : ℚ)
    3, .mul 502 475, .const (1 / 2 : ℚ) 0 0, .mul 504 446, .mul 504 448, .mul 504 450, .mul 504
    452, .mul 504 454, .mul 504 456, .mul 504 458, .mul 504 460, .mul 504 462, .mul 504 464, .mul
    504 466, .mul 504 468, .mul 504 470, .mul 504 472, .mul 504 474, .const (1 / 2 : ℚ) 0 0, .mul
    520 475, .mul 520 477, .mul 520 479, .mul 520 481, .mul 520 483, .mul 520 485, .mul 520 487,
    .mul 520 489, .mul 520 491, .mul 520 493, .mul 520 495, .mul 520 497, .mul 520 499, .mul 520
    501, .mul 520 503, .add 505 521, .add 506 522, .add 507 523, .add 508 524, .add 509 525, .add
    510 526, .add 511 527, .add 512 528, .add 513 529, .add 514 530, .add 515 531, .add 516 532,
    .add 517 533, .add 518 534, .add 519 535, .mul 445 536, .mul 445 537, .mul 445 538, .mul 445
    539, .mul 445 540, .mul 445 541, .mul 445 542, .mul 445 543, .mul 445 544, .mul 445 545, .mul
    445 546, .mul 445 547, .mul 445 548, .mul 445 549, .mul 445 550, .add 444 551, .add 441 553,
    .add 442 557, .add 443 565, .const lgC14 0 0, .char [2, 0], .const 0 2 1, .mul 572 571, .const
    (-4 : ℚ) 0 2, .mul 574 571, .const 0 (-8 : ℚ) 3, .mul 576 571, .char [-2, 0], .const 0 (-2 : ℚ)
    1, .mul 579 578, .const (-4 : ℚ) 0 2, .mul 581 578, .const 0 8 3, .mul 583 578, .const (1 / 2 :
    ℚ) 0 0, .mul 585 571, .mul 585 573, .mul 585 575, .mul 585 577, .const (1 / 2 : ℚ) 0 0, .mul
    590 578, .mul 590 580, .mul 590 582, .mul 590 584, .add 586 591, .add 587 592, .add 588 593,
    .add 589 594, .mul 570 595]

/-- Jet operations 600 to 799. -/
def lg00Ops3 : List SlpOp := [
  .mul 570 596, .mul 570 597, .mul 570 598, .add 566 599, .add 552 600, .add 554 601, .add 558 602,
    .const lgC15 0 0, .char [2, 2], .const 0 2 1, .mul 609 608, .const 0 2 1, .mul 611 608, .const
    (-4 : ℚ) 0 2, .mul 613 608, .const (-4 : ℚ) 0 2, .mul 615 608, .const (-4 : ℚ) 0 2, .mul 617
    608, .const (-4 : ℚ) 0 2, .mul 619 608, .const 0 (-8 : ℚ) 3, .mul 621 608, .const 0 (-8 : ℚ) 3,
    .mul 623 608, .const 0 (-8 : ℚ) 3, .mul 625 608, .const 0 (-8 : ℚ) 3, .mul 627 608, .const 0
    (-8 : ℚ) 3, .mul 629 608, .const 0 (-8 : ℚ) 3, .mul 631 608, .const 0 (-8 : ℚ) 3, .mul 633 608,
    .const 0 (-8 : ℚ) 3, .mul 635 608, .char [-2, -2], .const 0 (-2 : ℚ) 1, .mul 638 637, .const 0
    (-2 : ℚ) 1, .mul 640 637, .const (-4 : ℚ) 0 2, .mul 642 637, .const (-4 : ℚ) 0 2, .mul 644 637,
    .const (-4 : ℚ) 0 2, .mul 646 637, .const (-4 : ℚ) 0 2, .mul 648 637, .const 0 8 3, .mul 650
    637, .const 0 8 3, .mul 652 637, .const 0 8 3, .mul 654 637, .const 0 8 3, .mul 656 637, .const
    0 8 3, .mul 658 637, .const 0 8 3, .mul 660 637, .const 0 8 3, .mul 662 637, .const 0 8 3, .mul
    664 637, .const (1 / 2 : ℚ) 0 0, .mul 666 608, .mul 666 610, .mul 666 612, .mul 666 614, .mul
    666 616, .mul 666 618, .mul 666 620, .mul 666 622, .mul 666 624, .mul 666 626, .mul 666 628,
    .mul 666 630, .mul 666 632, .mul 666 634, .mul 666 636, .const (1 / 2 : ℚ) 0 0, .mul 682 637,
    .mul 682 639, .mul 682 641, .mul 682 643, .mul 682 645, .mul 682 647, .mul 682 649, .mul 682
    651, .mul 682 653, .mul 682 655, .mul 682 657, .mul 682 659, .mul 682 661, .mul 682 663, .mul
    682 665, .add 667 683, .add 668 684, .add 669 685, .add 670 686, .add 671 687, .add 672 688,
    .add 673 689, .add 674 690, .add 675 691, .add 676 692, .add 677 693, .add 678 694, .add 679
    695, .add 680 696, .add 681 697, .mul 607 698, .mul 607 699, .mul 607 700, .mul 607 701, .mul
    607 702, .mul 607 703, .mul 607 704, .mul 607 705, .mul 607 706, .mul 607 707, .mul 607 708,
    .mul 607 709, .mul 607 710, .mul 607 711, .mul 607 712, .add 603 713, .add 604 714, .add 567
    715, .add 605 716, .add 555 717, .add 556 718, .add 568 719, .add 606 720, .add 559 721, .add
    560 722, .add 561 723, .add 562 724, .add 563 725, .add 564 726, .add 569 727, .mul 405 728,
    .mul 405 729, .mul 405 730, .mul 406 728, .mul 407 728, .mul 405 731, .mul 405 732, .mul 406
    729, .mul 407 729, .mul 405 733, .mul 405 734, .mul 406 730, .mul 407 730, .mul 406 729, .mul
    406 730, .mul 408 728, .mul 407 729, .mul 407 730, .mul 409 728, .mul 405 735, .mul 405 736,
    .mul 406 731, .mul 407 731, .mul 405 737, .mul 405 738, .mul 406 732, .mul 407 732, .mul 406
    731, .mul 406 732, .mul 408 729, .mul 407 731, .mul 407 732, .mul 409 729, .mul 405 739, .mul
    405 740, .mul 406 733, .mul 407 733, .mul 405 741, .mul 405 742, .mul 406 734, .mul 407 734,
    .mul 406 733, .mul 406 734, .mul 408 730, .mul 407 733, .mul 407 734, .mul 409 730, .mul 406
    731, .mul 406 732, .mul 408 729, .mul 406 733, .mul 406 734, .mul 408 730, .mul 408 729, .mul
    408 730, .mul 407 731, .mul 407 732]

/-- Jet operations 800 to 999. -/
def lg00Ops4 : List SlpOp := [
  .mul 409 729, .mul 407 733, .mul 407 734, .mul 409 730, .mul 409 729, .mul 409 730, .add 390 743,
    .add 381 744, .add 325 745, .add 382 746, .add 326 747, .add 383 748, .add 384 750, .add 327
    753, .add 328 755, .add 385 756, .add 329 760, .add 386 762, .add 387 764, .add 388 770, .add
    331 781, .add 332 783, .add 333 788, .add 389 790, .add 335 802, .const (64009 / 50000000 : ℚ)
    0 0, .const (3 / 500 : ℚ) 0 0, .action 0, .const 1 0 0, .mul 826 827, .mul 826 828, .add 825
    829, .const (8306681881 / 12500000000000 : ℚ) 0 0, .const (3 / 500 : ℚ) 0 0, .action 1, .const
    1 0 0, .mul 833 834, .mul 833 835, .add 832 836, .const 1 0 0, .mul 839 838, .mul 839 837, .mul
    840 838, .mul 841 838, .mul 840 837, .add 843 844, .mul 841 837, .mul 841 837, .add 846 847,
    .mul 831 842, .mul 830 842, .mul 831 845, .mul 830 845, .mul 830 845, .mul 831 848, .mul 830
    848, .mul 830 848, .mul 830 848, .const lgC16 0 0, .const lgC17 0 0, .char [0, 2], .const 0 2
    1, .mul 861 860, .const (-4 : ℚ) 0 2, .mul 863 860, .const 0 (-8 : ℚ) 3, .mul 865 860, .char
    [0, -2], .const 0 (-2 : ℚ) 1, .mul 868 867, .const (-4 : ℚ) 0 2, .mul 870 867, .const 0 8 3,
    .mul 872 867, .const (1 / 2 : ℚ) 0 0, .mul 874 860, .mul 874 862, .mul 874 864, .mul 874 866,
    .const (1 / 2 : ℚ) 0 0, .mul 879 867, .mul 879 869, .mul 879 871, .mul 879 873, .add 875 880,
    .add 876 881, .add 877 882, .add 878 883, .mul 859 884, .mul 859 885, .mul 859 886, .mul 859
    887, .add 858 888, .const lgC18 0 0, .char [0, 4], .const 0 4 1, .mul 895 894, .const (-16 : ℚ)
    0 2, .mul 897 894, .const 0 (-64 : ℚ) 3, .mul 899 894, .char [0, -4], .const 0 (-4 : ℚ) 1, .mul
    902 901, .const (-16 : ℚ) 0 2, .mul 904 901, .const 0 64 3, .mul 906 901, .const (1 / 2 : ℚ) 0
    0, .mul 908 894, .mul 908 896, .mul 908 898, .mul 908 900, .const (1 / 2 : ℚ) 0 0, .mul 913
    901, .mul 913 903, .mul 913 905, .mul 913 907, .add 909 914, .add 910 915, .add 911 916, .add
    912 917, .mul 893 918, .mul 893 919, .mul 893 920, .mul 893 921, .add 892 922, .add 889 923,
    .add 890 924, .add 891 925, .const lgC19 0 0, .char [2, -4], .const 0 2 1, .mul 932 931, .const
    0 (-4 : ℚ) 1, .mul 934 931, .const (-4 : ℚ) 0 2, .mul 936 931, .const 8 0 2, .mul 938 931,
    .const 8 0 2, .mul 940 931, .const (-16 : ℚ) 0 2, .mul 942 931, .const 0 (-8 : ℚ) 3, .mul 944
    931, .const 0 16 3, .mul 946 931, .const 0 16 3, .mul 948 931, .const 0 (-32 : ℚ) 3, .mul 950
    931, .const 0 16 3, .mul 952 931, .const 0 (-32 : ℚ) 3, .mul 954 931, .const 0 (-32 : ℚ) 3,
    .mul 956 931, .const 0 64 3, .mul 958 931, .char [-2, 4], .const 0 (-2 : ℚ) 1, .mul 961 960,
    .const 0 4 1, .mul 963 960, .const (-4 : ℚ) 0 2, .mul 965 960, .const 8 0 2, .mul 967 960,
    .const 8 0 2, .mul 969 960, .const (-16 : ℚ) 0 2, .mul 971 960, .const 0 8 3, .mul 973 960,
    .const 0 (-16 : ℚ) 3, .mul 975 960, .const 0 (-16 : ℚ) 3, .mul 977 960, .const 0 32 3, .mul 979
    960, .const 0 (-16 : ℚ) 3, .mul 981 960, .const 0 32 3, .mul 983 960, .const 0 32 3, .mul 985
    960, .const 0 (-64 : ℚ) 3, .mul 987 960, .const (1 / 2 : ℚ) 0 0, .mul 989 931, .mul 989 933,
    .mul 989 935, .mul 989 937, .mul 989 939, .mul 989 941, .mul 989 943, .mul 989 945, .mul 989
    947, .mul 989 949]

/-- Jet operations 1000 to 1199. -/
def lg00Ops5 : List SlpOp := [
  .mul 989 951, .mul 989 953, .mul 989 955, .mul 989 957, .mul 989 959, .const (1 / 2 : ℚ) 0 0,
    .mul 1005 960, .mul 1005 962, .mul 1005 964, .mul 1005 966, .mul 1005 968, .mul 1005 970, .mul
    1005 972, .mul 1005 974, .mul 1005 976, .mul 1005 978, .mul 1005 980, .mul 1005 982, .mul 1005
    984, .mul 1005 986, .mul 1005 988, .add 990 1006, .add 991 1007, .add 992 1008, .add 993 1009,
    .add 994 1010, .add 995 1011, .add 996 1012, .add 997 1013, .add 998 1014, .add 999 1015, .add
    1000 1016, .add 1001 1017, .add 1002 1018, .add 1003 1019, .add 1004 1020, .mul 930 1021, .mul
    930 1022, .mul 930 1023, .mul 930 1024, .mul 930 1025, .mul 930 1026, .mul 930 1027, .mul 930
    1028, .mul 930 1029, .mul 930 1030, .mul 930 1031, .mul 930 1032, .mul 930 1033, .mul 930 1034,
    .mul 930 1035, .add 926 1036, .add 927 1038, .add 928 1042, .add 929 1050, .const lgC20 0 0,
    .char [2, -2], .const 0 2 1, .mul 1057 1056, .const 0 (-2 : ℚ) 1, .mul 1059 1056, .const (-4 :
    ℚ) 0 2, .mul 1061 1056, .const 4 0 2, .mul 1063 1056, .const 4 0 2, .mul 1065 1056, .const (-4
    : ℚ) 0 2, .mul 1067 1056, .const 0 (-8 : ℚ) 3, .mul 1069 1056, .const 0 8 3, .mul 1071 1056,
    .const 0 8 3, .mul 1073 1056, .const 0 (-8 : ℚ) 3, .mul 1075 1056, .const 0 8 3, .mul 1077
    1056, .const 0 (-8 : ℚ) 3, .mul 1079 1056, .const 0 (-8 : ℚ) 3, .mul 1081 1056, .const 0 8 3,
    .mul 1083 1056, .char [-2, 2], .const 0 (-2 : ℚ) 1, .mul 1086 1085, .const 0 2 1, .mul 1088
    1085, .const (-4 : ℚ) 0 2, .mul 1090 1085, .const 4 0 2, .mul 1092 1085, .const 4 0 2, .mul
    1094 1085, .const (-4 : ℚ) 0 2, .mul 1096 1085, .const 0 8 3, .mul 1098 1085, .const 0 (-8 : ℚ)
    3, .mul 1100 1085, .const 0 (-8 : ℚ) 3, .mul 1102 1085, .const 0 8 3, .mul 1104 1085, .const 0
    (-8 : ℚ) 3, .mul 1106 1085, .const 0 8 3, .mul 1108 1085, .const 0 8 3, .mul 1110 1085, .const
    0 (-8 : ℚ) 3, .mul 1112 1085, .const (1 / 2 : ℚ) 0 0, .mul 1114 1056, .mul 1114 1058, .mul 1114
    1060, .mul 1114 1062, .mul 1114 1064, .mul 1114 1066, .mul 1114 1068, .mul 1114 1070, .mul 1114
    1072, .mul 1114 1074, .mul 1114 1076, .mul 1114 1078, .mul 1114 1080, .mul 1114 1082, .mul 1114
    1084, .const (1 / 2 : ℚ) 0 0, .mul 1130 1085, .mul 1130 1087, .mul 1130 1089, .mul 1130 1091,
    .mul 1130 1093, .mul 1130 1095, .mul 1130 1097, .mul 1130 1099, .mul 1130 1101, .mul 1130 1103,
    .mul 1130 1105, .mul 1130 1107, .mul 1130 1109, .mul 1130 1111, .mul 1130 1113, .add 1115 1131,
    .add 1116 1132, .add 1117 1133, .add 1118 1134, .add 1119 1135, .add 1120 1136, .add 1121 1137,
    .add 1122 1138, .add 1123 1139, .add 1124 1140, .add 1125 1141, .add 1126 1142, .add 1127 1143,
    .add 1128 1144, .add 1129 1145, .mul 1055 1146, .mul 1055 1147, .mul 1055 1148, .mul 1055 1149,
    .mul 1055 1150, .mul 1055 1151, .mul 1055 1152, .mul 1055 1153, .mul 1055 1154, .mul 1055 1155,
    .mul 1055 1156, .mul 1055 1157, .mul 1055 1158, .mul 1055 1159, .mul 1055 1160, .add 1051 1161,
    .add 1037 1162, .add 1052 1163, .add 1039 1164, .add 1040 1165, .add 1041 1166, .add 1053 1167,
    .add 1043 1168, .add 1044 1169, .add 1045 1170, .add 1046 1171, .add 1047 1172, .add 1048 1173,
    .add 1049 1174, .add 1054 1175, .const lgC21 0 0, .char [2, 0], .const 0 2 1, .mul 1193 1192,
    .const (-4 : ℚ) 0 2, .mul 1195 1192, .const 0 (-8 : ℚ) 3, .mul 1197 1192, .char [-2, 0]]


end KAM.LG00Cert
