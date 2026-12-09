import FractionalDeficit.SmallGraphs

namespace FractionalDeficit.Local

inductive DegreeTree where
  | empty
  | node (key : ℕ) (codes : List (Fin 1024)) (left right : DegreeTree)

def degreeBuckets : DegreeTree :=
  .node 9362 [220, 234, 316, 358, 425, 453, 570, 598, 665, 707, 789, 803]
    (.node 5276 [63]
      (.node 4232 [272]
        (.node 1107 [39]
          (.node 592 [48]
            (.node 513 [4]
              (.node 74 [3]
                (.node 65 [2]
                  (.node 9 [1]
                    (.node 0 [0]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 72 [16]
                    (.empty)
                    (.empty)))
                (.node 137 [18]
                  (.node 81 [17]
                    (.empty)
                    (.empty))
                  (.node 146 [19]
                    (.empty)
                    (.empty))))
              (.node 576 [128]
                (.node 522 [5]
                  (.node 520 [32]
                    (.empty)
                    (.empty))
                  (.node 529 [33]
                    (.empty)
                    (.empty)))
                (.node 585 [20, 34, 129]
                  (.node 578 [6]
                    (.empty)
                    (.empty))
                  (.node 587 [7]
                    (.empty)
                    (.empty)))))
            (.node 713 [146]
              (.node 650 [22, 131]
                (.node 641 [130]
                  (.node 601 [49]
                    (.node 594 [21, 35]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 648 [144]
                    (.empty)
                    (.empty)))
                (.node 659 [23]
                  (.node 657 [50, 145]
                    (.empty)
                    (.empty))
                  (.node 666 [51]
                    (.empty)
                    (.empty))))
              (.node 1089 [132]
                (.node 1033 [36]
                  (.node 722 [147]
                    (.empty)
                    (.empty))
                  (.node 1042 [37]
                    (.empty)
                    (.empty)))
                (.node 1098 [38, 133]
                  (.node 1096 [160]
                    (.empty)
                    (.empty))
                  (.node 1105 [52, 161]
                    (.empty)
                    (.empty))))))
          (.node 1683 [167]
            (.node 1226 [150]
              (.node 1168 [176]
                (.node 1161 [148, 162]
                  (.node 1154 [134]
                    (.node 1114 [53]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 1163 [135]
                    (.empty)
                    (.empty)))
                (.node 1177 [177]
                  (.node 1170 [54, 149, 163]
                    (.empty)
                    (.empty))
                  (.node 1179 [55]
                    (.empty)
                    (.empty))))
              (.node 1609 [164]
                (.node 1235 [151]
                  (.node 1233 [178]
                    (.empty)
                    (.empty))
                  (.node 1242 [179]
                    (.empty)
                    (.empty)))
                (.node 1674 [166]
                  (.node 1618 [165]
                    (.empty)
                    (.empty))
                  (.node 1681 [180]
                    (.empty)
                    (.empty)))))
            (.node 4160 [256]
              (.node 4097 [8]
                (.node 1746 [182]
                  (.node 1690 [181]
                    (.empty)
                    (.empty))
                  (.node 1755 [183]
                    (.empty)
                    (.empty)))
                (.node 4106 [9]
                  (.node 4104 [64]
                    (.empty)
                    (.empty))
                  (.node 4113 [65]
                    (.empty)
                    (.empty))))
              (.node 4176 [80]
                (.node 4169 [24, 66, 257]
                  (.node 4162 [10]
                    (.empty)
                    (.empty))
                  (.node 4171 [11]
                    (.empty)
                    (.empty)))
                (.node 4185 [81]
                  (.node 4178 [25, 67]
                    (.empty)
                    (.empty))
                  (.node 4225 [258]
                    (.empty)
                    (.empty)))))))
        (.node 4801 [386]
          (.node 4682 [28, 42, 70, 137, 261, 515]
            (.node 4617 [40, 68, 513]
              (.node 4297 [274]
                (.node 4243 [27]
                  (.node 4241 [82, 273]
                    (.node 4234 [26, 259]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 4250 [83]
                    (.empty)
                    (.empty)))
                (.node 4608 [512]
                  (.node 4306 [275]
                    (.empty)
                    (.empty))
                  (.node 4610 [12]
                    (.empty)
                    (.empty))))
              (.node 4633 [97]
                (.node 4624 [96]
                  (.node 4619 [13]
                    (.empty)
                    (.empty))
                  (.node 4626 [41, 69]
                    (.empty)
                    (.empty)))
                (.node 4675 [14]
                  (.node 4673 [136, 260, 514]
                    (.empty)
                    (.empty))
                  (.node 4680 [192, 288, 528]
                    (.empty)
                    (.empty)))))
            (.node 4745 [152, 194, 276, 290, 385, 530]
              (.node 4698 [57, 85, 99]
                (.node 4691 [29, 43, 71]
                  (.node 4689 [56, 84, 98, 193, 289, 529]
                    (.node 4684 [15]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 4696 [112]
                    (.empty)
                    (.empty)))
                (.node 4736 [384]
                  (.node 4705 [113]
                    (.empty)
                    (.empty))
                  (.node 4738 [138, 262]
                    (.empty)
                    (.empty))))
              (.node 4756 [31]
                (.node 4752 [208, 304]
                  (.node 4747 [30, 139, 263]
                    (.empty)
                    (.empty))
                  (.node 4754 [58, 86, 153, 195, 277, 291, 531]
                    (.empty)
                    (.empty)))
                (.node 4763 [59, 87]
                  (.node 4761 [114, 209, 305]
                    (.empty)
                    (.empty))
                  (.node 4770 [115]
                    (.empty)
                    (.empty))))))
          (.node 5195 [46, 141, 519]
            (.node 5128 [544]
              (.node 4826 [211, 307]
                (.node 4817 [210, 306, 401]
                  (.node 4810 [154, 278, 387]
                    (.node 4808 [400]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 4819 [155, 279]
                    (.empty)
                    (.empty)))
                (.node 4882 [403]
                  (.node 4873 [402]
                    (.empty)
                    (.empty))
                  (.node 5121 [516]
                    (.empty)
                    (.empty))))
              (.node 5146 [101]
                (.node 5137 [100, 545]
                  (.node 5130 [44, 517]
                    (.empty)
                    (.empty))
                  (.node 5139 [45]
                    (.empty)
                    (.empty)))
                (.node 5186 [140, 518]
                  (.node 5184 [640]
                    (.empty)
                    (.empty))
                  (.node 5193 [168, 196, 292, 532, 546, 641]
                    (.empty)
                    (.empty)))))
            (.node 5251 [142]
              (.node 5209 [116, 225, 561]
                (.node 5202 [60, 102, 169, 197, 293, 533, 547]
                  (.node 5200 [224, 560]
                    (.empty)
                    (.empty))
                  (.node 5204 [47]
                    (.empty)
                    (.empty)))
                (.node 5218 [117]
                  (.node 5211 [61, 103]
                    (.empty)
                    (.empty))
                  (.node 5249 [388, 642]
                    (.empty)
                    (.empty))))
              (.node 5265 [184, 212, 226, 308, 417, 562, 657]
                (.node 5258 [156, 170, 198, 294, 389, 534, 643]
                  (.node 5256 [416, 656]
                    (.empty)
                    (.empty))
                  (.node 5260 [143]
                    (.empty)
                    (.empty)))
                (.node 5272 [240]
                  (.node 5267 [62, 157, 171, 199, 295, 535]
                    (.empty)
                    (.empty))
                  (.node 5274 [118, 185, 213, 227, 309, 563]
                    (.empty)
                    (.empty))))))))
      (.node 8410 [339]
        (.node 5841 [436, 690]
          (.node 5650 [549]
            (.node 5337 [242, 433]
              (.node 5323 [158, 391]
                (.node 5314 [390]
                  (.node 5283 [119]
                    (.node 5281 [241]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 5321 [404, 418, 658]
                    (.empty)
                    (.empty)))
                (.node 5330 [186, 214, 310, 405, 419, 659]
                  (.node 5328 [432]
                    (.empty)
                    (.empty))
                  (.node 5332 [159]
                    (.empty)
                    (.empty))))
              (.node 5393 [434]
                (.node 5346 [243]
                  (.node 5339 [187, 215, 311]
                    (.empty)
                    (.empty))
                  (.node 5386 [406]
                    (.empty)
                    (.empty)))
                (.node 5402 [435]
                  (.node 5395 [407]
                    (.empty)
                    (.empty))
                  (.node 5641 [548]
                    (.empty)
                    (.empty)))))
            (.node 5771 [174, 647]
              (.node 5715 [173, 551]
                (.node 5706 [172, 550, 645]
                  (.node 5704 [672]
                    (.node 5697 [644]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 5713 [228, 564, 673]
                    (.empty)
                    (.empty)))
                (.node 5762 [646]
                  (.node 5722 [229, 565]
                    (.empty)
                    (.empty))
                  (.node 5769 [420, 660, 674]
                    (.empty)
                    (.empty))))
              (.node 5785 [244, 689]
                (.node 5778 [188, 230, 421, 566, 661, 675]
                  (.node 5776 [688]
                    (.empty)
                    (.empty))
                  (.node 5780 [175]
                    (.empty)
                    (.empty)))
                (.node 5794 [245]
                  (.node 5787 [189, 231, 567]
                    (.empty)
                    (.empty))
                  (.node 5834 [422, 662]
                    (.empty)
                    (.empty))))))
          (.node 8257 [264]
            (.node 6282 [678]
              (.node 5906 [438]
                (.node 5852 [191]
                  (.node 5850 [246, 437, 691]
                    (.node 5843 [190, 423, 663]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 5859 [247]
                    (.empty)
                    (.empty)))
                (.node 6217 [676]
                  (.node 5915 [439]
                    (.empty)
                    (.empty))
                  (.node 6226 [677]
                    (.empty)
                    (.empty))))
              (.node 6354 [694]
                (.node 6291 [679]
                  (.node 6289 [692]
                    (.empty)
                    (.empty))
                  (.node 6298 [693]
                    (.empty)
                    (.empty)))
                (.node 8201 [72]
                  (.node 6363 [695]
                    (.empty)
                    (.empty))
                  (.node 8210 [73]
                    (.empty)
                    (.empty)))))
            (.node 8331 [267]
              (.node 8275 [75]
                (.node 8266 [74, 265]
                  (.node 8264 [320]
                    (.empty)
                    (.empty))
                  (.node 8273 [88, 321]
                    (.empty)
                    (.empty)))
                (.node 8322 [266]
                  (.node 8282 [89]
                    (.empty)
                    (.empty))
                  (.node 8329 [280, 322]
                    (.empty)
                    (.empty))))
              (.node 8347 [91]
                (.node 8338 [90, 281, 323]
                  (.node 8336 [336]
                    (.empty)
                    (.empty))
                  (.node 8345 [337]
                    (.empty)
                    (.empty)))
                (.node 8401 [338]
                  (.node 8394 [282]
                    (.empty)
                    (.empty))
                  (.node 8403 [283]
                    (.empty)
                    (.empty)))))))
        (.node 8914 [218, 314, 342, 409, 451, 787]
          (.node 8833 [392, 770]
            (.node 8777 [200, 296, 324, 536, 578, 769]
              (.node 8723 [77]
                (.node 8714 [76, 521]
                  (.node 8712 [576]
                    (.node 8705 [520]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 8721 [104, 577]
                    (.empty)
                    (.empty)))
                (.node 8768 [768]
                  (.node 8730 [105]
                    (.empty)
                    (.empty))
                  (.node 8770 [268, 522]
                    (.empty)
                    (.empty))))
              (.node 8788 [79]
                (.node 8784 [352, 592]
                  (.node 8779 [78, 269, 523]
                    (.empty)
                    (.empty))
                  (.node 8786 [92, 106, 201, 297, 325, 537, 579]
                    (.empty)
                    (.empty)))
                (.node 8795 [93, 107]
                  (.node 8793 [120, 353, 593]
                    (.empty)
                    (.empty))
                  (.node 8802 [121]
                    (.empty)
                    (.empty)))))
            (.node 8858 [122, 217, 313, 341, 355, 595]
              (.node 8844 [271]
                (.node 8840 [448, 784]
                  (.node 8835 [270]
                    (.empty)
                    (.empty))
                  (.node 8842 [202, 284, 298, 326, 393, 538, 771]
                    (.empty)
                    (.empty)))
                (.node 8851 [94, 203, 285, 299, 327, 539]
                  (.node 8849 [216, 312, 340, 354, 449, 594, 785]
                    (.empty)
                    (.empty))
                  (.node 8856 [368]
                    (.empty)
                    (.empty))))
              (.node 8898 [394]
                (.node 8865 [369]
                  (.node 8860 [95]
                    (.empty)
                    (.empty))
                  (.node 8867 [123]
                    (.empty)
                    (.empty)))
                (.node 8907 [286, 395]
                  (.node 8905 [408, 450, 786]
                    (.empty)
                    (.empty))
                  (.node 8912 [464]
                    (.empty)
                    (.empty))))))
          (.node 9283 [526]
            (.node 9218 [524]
              (.node 8970 [410]
                (.node 8923 [219, 315, 343]
                  (.node 8921 [370, 465]
                    (.node 8916 [287]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 8930 [371]
                    (.empty)
                    (.empty)))
                (.node 8979 [411]
                  (.node 8977 [466]
                    (.empty)
                    (.empty))
                  (.node 8986 [467]
                    (.empty)
                    (.empty))))
              (.node 9234 [108, 553, 581]
                (.node 9227 [525]
                  (.node 9225 [552, 580]
                    (.empty)
                    (.empty))
                  (.node 9232 [608]
                    (.empty)
                    (.empty)))
                (.node 9243 [109]
                  (.node 9241 [609]
                    (.empty)
                    (.empty))
                  (.node 9281 [648, 772]
                    (.empty)
                    (.empty)))))
            (.node 9308 [111]
              (.node 9297 [232, 356, 568, 596, 610, 705, 801]
                (.node 9290 [204, 300, 540, 554, 582, 649, 773]
                  (.node 9288 [704, 800]
                    (.empty)
                    (.empty))
                  (.node 9292 [527]
                    (.empty)
                    (.empty)))
                (.node 9304 [624]
                  (.node 9299 [110, 205, 301, 541, 555, 583]
                    (.empty)
                    (.empty))
                  (.node 9306 [124, 233, 357, 569, 597, 611]
                    (.empty)
                    (.empty))))
              (.node 9346 [396, 650, 774]
                (.node 9315 [125]
                  (.node 9313 [625]
                    (.empty)
                    (.empty))
                  (.node 9344 [896]
                    (.empty)
                    (.empty)))
                (.node 9355 [206, 302, 397, 542, 651, 775]
                  (.node 9353 [424, 452, 664, 706, 788, 802, 897]
                    (.empty)
                    (.empty))
                  (.node 9360 [480, 720, 816]
                    (.empty)
                    (.empty)))))))))
    (.node 13450 [460, 714, 796, 810, 838, 905]
      (.node 10321 [740]
        (.node 9812 [559]
          (.node 9443 [251, 375]
            (.node 9418 [412, 426, 454, 666, 790, 899]
              (.node 9380 [127]
                (.node 9371 [126, 221, 235, 317, 359, 571, 599]
                  (.node 9369 [248, 372, 481, 626, 721, 817]
                    (.node 9364 [207, 303, 543]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 9378 [249, 373, 627]
                    (.empty)
                    (.empty)))
                (.node 9411 [398]
                  (.node 9409 [898]
                    (.empty)
                    (.empty))
                  (.node 9416 [912]
                    (.empty)
                    (.empty))))
              (.node 9432 [496]
                (.node 9425 [440, 468, 482, 722, 818, 913]
                  (.node 9420 [399]
                    (.empty)
                    (.empty))
                  (.node 9427 [222, 318, 413, 427, 455, 667, 791]
                    (.empty)
                    (.empty)))
                (.node 9436 [223, 319]
                  (.node 9434 [250, 374, 441, 469, 483, 723, 819]
                    (.empty)
                    (.empty))
                  (.node 9441 [497]
                    (.empty)
                    (.empty)))))
            (.node 9745 [612]
              (.node 9497 [498]
                (.node 9490 [442, 470, 915]
                  (.node 9483 [414]
                    (.node 9481 [914]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 9492 [415]
                    (.empty)
                    (.empty)))
                (.node 9506 [499]
                  (.node 9499 [443, 471]
                    (.empty)
                    (.empty))
                  (.node 9738 [556]
                    (.empty)
                    (.empty))))
              (.node 9801 [680, 708, 804]
                (.node 9754 [613]
                  (.node 9747 [557]
                    (.empty)
                    (.empty))
                  (.node 9794 [652]
                    (.empty)
                    (.empty)))
                (.node 9808 [736]
                  (.node 9803 [558, 653]
                    (.empty)
                    (.empty))
                  (.node 9810 [236, 572, 614, 681, 709, 805]
                    (.empty)
                    (.empty))))))
          (.node 9929 [916, 930]
            (.node 9873 [484, 696, 724, 738, 820, 929]
              (.node 9859 [654]
                (.node 9826 [629]
                  (.node 9819 [237, 573, 615]
                    (.node 9817 [628, 737]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 9857 [900]
                    (.empty)
                    (.empty)))
                (.node 9866 [428, 668, 682, 710, 806, 901]
                  (.node 9864 [928]
                    (.empty)
                    (.empty))
                  (.node 9868 [655]
                    (.empty)
                    (.empty))))
              (.node 9884 [239, 575]
                (.node 9880 [752]
                  (.node 9875 [238, 429, 574, 669, 683, 711, 807]
                    (.empty)
                    (.empty))
                  (.node 9882 [252, 485, 630, 697, 725, 739, 821]
                    (.empty)
                    (.empty)))
                (.node 9891 [253, 631]
                  (.node 9889 [753]
                    (.empty)
                    (.empty))
                  (.node 9922 [902]
                    (.empty)
                    (.empty)))))
            (.node 9956 [255]
              (.node 9940 [431, 671]
                (.node 9936 [944]
                  (.node 9931 [430, 670, 903]
                    (.empty)
                    (.empty))
                  (.node 9938 [444, 486, 698, 726, 822, 917, 931]
                    (.empty)
                    (.empty)))
                (.node 9947 [254, 445, 487, 699, 727, 823]
                  (.node 9945 [500, 754, 945]
                    (.empty)
                    (.empty))
                  (.node 9954 [501, 755]
                    (.empty)
                    (.empty))))
              (.node 10010 [502, 947]
                (.node 10001 [946]
                  (.node 9994 [918]
                    (.empty)
                    (.empty))
                  (.node 10003 [446, 919]
                    (.empty)
                    (.empty)))
                (.node 10019 [503]
                  (.node 10012 [447]
                    (.empty)
                    (.empty))
                  (.node 10314 [684]
                    (.empty)
                    (.empty)))))))
        (.node 12930 [778]
          (.node 10523 [951]
            (.node 10402 [757]
              (.node 10386 [700, 742, 933]
                (.node 10377 [932]
                  (.node 10330 [741]
                    (.node 10323 [685]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 10379 [686]
                    (.empty)
                    (.empty)))
                (.node 10393 [756]
                  (.node 10388 [687]
                    (.empty)
                    (.empty))
                  (.node 10395 [701, 743]
                    (.empty)
                    (.empty))))
              (.node 10458 [758, 949]
                (.node 10449 [948]
                  (.node 10442 [934]
                    (.empty)
                    (.empty))
                  (.node 10451 [702, 935]
                    (.empty)
                    (.empty)))
                (.node 10467 [759]
                  (.node 10460 [703]
                    (.empty)
                    (.empty))
                  (.node 10514 [950]
                    (.empty)
                    (.empty)))))
            (.node 12809 [584]
              (.node 12435 [331]
                (.node 12426 [330]
                  (.node 12370 [329]
                    (.node 12361 [328]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 12433 [344]
                    (.empty)
                    (.empty)))
                (.node 12498 [346]
                  (.node 12442 [345]
                    (.empty)
                    (.empty))
                  (.node 12507 [347]
                    (.empty)
                    (.empty))))
              (.node 12874 [332, 586, 777]
                (.node 12865 [776]
                  (.node 12818 [585]
                    (.empty)
                    (.empty))
                  (.node 12872 [832]
                    (.empty)
                    (.empty)))
                (.node 12883 [333, 587]
                  (.node 12881 [360, 600, 833]
                    (.empty)
                    (.empty))
                  (.node 12890 [361, 601]
                    (.empty)
                    (.empty))))))
          (.node 13322 [588]
            (.node 13002 [458, 794]
              (.node 12948 [335]
                (.node 12944 [848]
                  (.node 12939 [334, 779]
                    (.node 12937 [456, 792, 834]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 12946 [348, 362, 457, 602, 793, 835]
                    (.empty)
                    (.empty)))
                (.node 12955 [349, 363, 603]
                  (.node 12953 [376, 849]
                    (.empty)
                    (.empty))
                  (.node 12962 [377]
                    (.empty)
                    (.empty))))
              (.node 13020 [351]
                (.node 13011 [350, 459, 795]
                  (.node 13009 [472, 850]
                    (.empty)
                    (.empty))
                  (.node 13018 [378, 473, 851]
                    (.empty)
                    (.empty)))
                (.node 13074 [474]
                  (.node 13027 [379]
                    (.empty)
                    (.empty))
                  (.node 13083 [475]
                    (.empty)
                    (.empty)))))
            (.node 13394 [364, 604, 618, 713, 809, 837]
              (.node 13378 [780]
                (.node 13331 [589]
                  (.node 13329 [616]
                    (.empty)
                    (.empty))
                  (.node 13338 [617]
                    (.empty)
                    (.empty)))
                (.node 13387 [590, 781]
                  (.node 13385 [712, 808, 836]
                    (.empty)
                    (.empty))
                  (.node 13392 [864]
                    (.empty)
                    (.empty))))
              (.node 13410 [633]
                (.node 13401 [632, 865]
                  (.node 13396 [591]
                    (.empty)
                    (.empty))
                  (.node 13403 [365, 605, 619]
                    (.empty)
                    (.empty)))
                (.node 13443 [782]
                  (.node 13441 [904]
                    (.empty)
                    (.empty))
                  (.node 13448 [960]
                    (.empty)
                    (.empty))))))))
      (.node 14499 [765]
        (.node 13961 [936, 964]
          (.node 13538 [505, 883]
            (.node 13506 [906]
              (.node 13466 [380, 489, 634, 729, 825, 853, 867]
                (.node 13459 [366, 461, 606, 715, 797, 811, 839]
                  (.node 13457 [488, 728, 824, 852, 866, 961]
                    (.node 13452 [783]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 13464 [880]
                    (.empty)
                    (.empty)))
                (.node 13473 [881]
                  (.node 13468 [367, 607]
                    (.empty)
                    (.empty))
                  (.node 13475 [381, 635]
                    (.empty)
                    (.empty))))
              (.node 13522 [476, 490, 730, 826, 854, 921, 963]
                (.node 13515 [462, 798, 907]
                  (.node 13513 [920, 962]
                    (.empty)
                    (.empty))
                  (.node 13520 [976]
                    (.empty)
                    (.empty)))
                (.node 13529 [504, 882, 977]
                  (.node 13524 [463, 799]
                    (.empty)
                    (.empty))
                  (.node 13531 [382, 477, 491, 731, 827, 855]
                    (.empty)
                    (.empty)))))
            (.node 13851 [621]
              (.node 13594 [506, 979]
                (.node 13585 [978]
                  (.node 13578 [922]
                    (.node 13540 [383]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 13587 [478, 923]
                    (.empty)
                    (.empty)))
                (.node 13603 [507]
                  (.node 13596 [479]
                    (.empty)
                    (.empty))
                  (.node 13842 [620]
                    (.empty)
                    (.empty))))
              (.node 13914 [636, 745, 869]
                (.node 13905 [744, 868]
                  (.node 13898 [716, 812]
                    (.empty)
                    (.empty))
                  (.node 13907 [622, 717, 813]
                    (.empty)
                    (.empty)))
                (.node 13923 [637]
                  (.node 13916 [623]
                    (.empty)
                    (.empty))
                  (.node 13954 [908]
                    (.empty)
                    (.empty))))))
          (.node 14049 [1009]
            (.node 14019 [910]
              (.node 13977 [760, 884, 993]
                (.node 13970 [492, 732, 746, 828, 870, 937, 965]
                  (.node 13968 [992]
                    (.node 13963 [718, 814, 909]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 13972 [719, 815]
                    (.empty)
                    (.empty)))
                (.node 13986 [761, 885]
                  (.node 13979 [493, 638, 733, 747, 829, 871]
                    (.empty)
                    (.empty))
                  (.node 13988 [639]
                    (.empty)
                    (.empty))))
              (.node 14035 [494, 734, 830, 925, 939, 967]
                (.node 14028 [911]
                  (.node 14026 [924, 938, 966]
                    (.empty)
                    (.empty))
                  (.node 14033 [952, 980, 994]
                    (.empty)
                    (.empty)))
                (.node 14042 [508, 762, 886, 953, 981, 995]
                  (.node 14040 [1008]
                    (.empty)
                    (.empty))
                  (.node 14044 [495, 735, 831]
                    (.empty)
                    (.empty)))))
            (.node 14116 [511]
              (.node 14100 [927]
                (.node 14091 [926]
                  (.node 14051 [509, 763, 887]
                    (.empty)
                    (.empty))
                  (.node 14098 [954, 982]
                    (.empty)
                    (.empty)))
                (.node 14107 [510, 955, 983]
                  (.node 14105 [1010]
                    (.empty)
                    (.empty))
                  (.node 14114 [1011]
                    (.empty)
                    (.empty))))
              (.node 14481 [996]
                (.node 14427 [749]
                  (.node 14418 [748]
                    (.empty)
                    (.empty))
                  (.node 14474 [940]
                    (.empty)
                    (.empty)))
                (.node 14490 [764, 997]
                  (.node 14483 [750, 941]
                    (.empty)
                    (.empty))
                  (.node 14492 [751]
                    (.empty)
                    (.empty)))))))
        (.node 17619 [862, 971]
          (.node 17050 [857]
            (.node 14618 [1014]
              (.node 14555 [766, 957, 999]
                (.node 14548 [943]
                  (.node 14546 [956, 998]
                    (.node 14539 [942]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 14553 [1012]
                    (.empty)
                    (.empty)))
                (.node 14564 [767]
                  (.node 14562 [1013]
                    (.empty)
                    (.empty))
                  (.node 14611 [958]
                    (.empty)
                    (.empty))))
              (.node 16978 [841]
                (.node 14627 [1015]
                  (.node 14620 [959]
                    (.empty)
                    (.empty))
                  (.node 16969 [840]
                    (.empty)
                    (.empty)))
                (.node 17041 [856]
                  (.node 17034 [842]
                    (.empty)
                    (.empty))
                  (.node 17043 [843]
                    (.empty)
                    (.empty)))))
            (.node 17547 [846]
              (.node 17489 [872]
                (.node 17115 [859]
                  (.node 17106 [858]
                    (.empty)
                    (.empty))
                  (.node 17482 [844]
                    (.empty)
                    (.empty)))
                (.node 17498 [873]
                  (.node 17491 [845]
                    (.empty)
                    (.empty))
                  (.node 17545 [968]
                    (.empty)
                    (.empty))))
              (.node 17563 [861, 875]
                (.node 17556 [847]
                  (.node 17554 [860, 874, 969]
                    (.empty)
                    (.empty))
                  (.node 17561 [888]
                    (.empty)
                    (.empty)))
                (.node 17610 [970]
                  (.node 17570 [889]
                    (.empty)
                    (.empty))
                  (.node 17617 [984]
                    (.empty)
                    (.empty))))))
          (.node 18137 [1016]
            (.node 18065 [1000]
              (.node 17691 [987]
                (.node 17635 [891]
                  (.node 17628 [863]
                    (.node 17626 [890, 985]
                      (.empty)
                      (.empty))
                    (.empty))
                  (.node 17682 [986]
                    (.empty)
                    (.empty)))
                (.node 18011 [877]
                  (.node 18002 [876]
                    (.empty)
                    (.empty))
                  (.node 18058 [972]
                    (.empty)
                    (.empty))))
              (.node 18083 [893]
                (.node 18074 [892, 1001]
                  (.node 18067 [878, 973]
                    (.empty)
                    (.empty))
                  (.node 18076 [879]
                    (.empty)
                    (.empty)))
                (.node 18130 [988, 1002]
                  (.node 18123 [974]
                    (.empty)
                    (.empty))
                  (.node 18132 [975]
                    (.empty)
                    (.empty)))))
            (.node 18578 [1004]
              (.node 18195 [990]
                (.node 18146 [1017]
                  (.node 18139 [894, 989, 1003]
                    (.empty)
                    (.empty))
                  (.node 18148 [895]
                    (.empty)
                    (.empty)))
                (.node 18204 [991]
                  (.node 18202 [1018]
                    (.empty)
                    (.empty))
                  (.node 18211 [1019]
                    (.empty)
                    (.empty))))
              (.node 18652 [1007]
                (.node 18643 [1006]
                  (.node 18587 [1005]
                    (.empty)
                    (.empty))
                  (.node 18650 [1020]
                    (.empty)
                    (.empty)))
                (.node 18715 [1022]
                  (.node 18659 [1021]
                    (.empty)
                    (.empty))
                  (.node 18724 [1023]
                    (.empty)
                    (.empty)))))))))

end FractionalDeficit.Local
