module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Word

/-! Readings with two marks in two large boxes. The reading at smaller radii in one box is at most the reading at full radii in the other box, up to the ring of the two marks times the leg pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge (response freeGraph)
open Bridge.Sector (residual)
open Bridge.Occupation (double)
open Bridge.Prediction (region mem_region)
open Bridge.Chain.Lattice (pos neg value_shift)
open Harmonic (Label Limit.Joint)
open Harmonic.Spatial (point index)
open Height.Wave (Space)
open State Full
open Qualification (amplitude amplitude_pos)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α r ε ρ : ℝ} {n L : ℕ} {a b f h κ φ ψ : Space → ℝ} {S T : Arrival}


/-- One leg pair and one mark pair on the path a, x, y, b. -/
def pathLabel : Fin 4 → Label := ![.plus,.doubleMinus,.doublePlus,.minus]

theorem path_residual {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E) (a x y b : I) :
    residual g 1 (pos pathLabel ![a,x,y,b]) (neg pathLabel ![a,x,y,b]) =
      residual g 1 (Pi.single a 1+double y) (Pi.single b 1+double x) := by
  congr 1
  · rw [pos,Fin.sum_univ_four,double_eq]
    change (1:ℕ)•Pi.single a 1+(0:ℕ)•Pi.single x 1+(2:ℕ)•Pi.single y 1+(0:ℕ)•Pi.single b 1 = _
    rw [one_smul,zero_smul,zero_smul,two_nsmul,add_zero,add_zero]
  · rw [neg,Fin.sum_univ_four,double_eq]
    change (0:ℕ)•Pi.single a 1+(2:ℕ)•Pi.single x 1+(0:ℕ)•Pi.single y 1+(1:ℕ)•Pi.single b 1 = _
    rw [one_smul,zero_smul,zero_smul,two_nsmul,zero_add,add_zero,add_comm]

theorem path_norm (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    Harmonic.norm ν R pathLabel = axial ν R*amplitude ν R^2 := by
  rw [Harmonic.norm,Harmonic.scale,Fin.prod_univ_four]
  change Real.sqrt (axial ν R)*amplitude ν R*amplitude ν R*Real.sqrt (axial ν R) = _
  have := Real.mul_self_sqrt (Threshold.axial_pos hν R).le
  linear_combination (amplitude ν R^2)*this

/-- The word of a path at positions relative to the centre. -/
def wordAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (a x y b : Site) : ℝ := Harmonic.value ν pathLabel ![a,x,y,b]

theorem faithful_word (hν : IsFreeBoundaryState betaChi ν) {Λ : Finset Site} {o : Site} (hw : Faithful ν n o Λ) {a x y b : ↥Λ}
    (ha : a.val ∈ region o (n*2^n)) (hx : x.val ∈ region o (n*2^n)) (hy : y.val ∈ region o (n*2^n)) (hb : b.val ∈ region o (n*2^n)) :
    |residual (freeGraph betaChi_pos.le Λ) 1 (Pi.single a 1+double y) (Pi.single b 1+double x)-
      wordAt ν (a.val-o) (x.val-o) (y.val-o) (b.val-o)| ≤ axial ν (2^n)*amplitude ν (2^n)^2/((n:ℝ)+1) := by
  have h := hw.2 4 (by decide) pathLabel ![a,x,y,b] fun i => by fin_cases i; exacts [ha,hx,hy,hb]
  rw [path_residual,path_norm hν] at h
  have e : Harmonic.value ν pathLabel (fun i => ((![a,x,y,b] : Fin 4 → ↥Λ) i).val) =
      wordAt ν (a.val-o) (x.val-o) (y.val-o) (b.val-o) := by
    rw [wordAt,← value_shift hν pathLabel ![a.val-o,x.val-o,y.val-o,b.val-o] o]
    congr 1
    funext i
    fin_cases i
    exacts [(add_sub_cancel o a.val).symm,(add_sub_cancel o x.val).symm,(add_sub_cancel o y.val).symm,(add_sub_cancel o b.val).symm]
  rwa [e] at h

/-- Four windows against a function close to a kernel on the box. -/
theorem four_close {Λ : Finset Site} {o : Site} (hw : Faithful ν n o Λ) (ha : Window a r) (hφ : Window φ r) (hψ : Window ψ r)
    (hb : Window b r) (hr : r ≤ L) (hL : L ≤ n) {T : ↥Λ → ↥Λ → ↥Λ → ↥Λ → ℝ} {J : Site → Site → Site → Site → ℝ} {e : ℝ}
    (h : ∀ c x y d : ↥Λ, c.val ∈ region o (n*2^n) → x.val ∈ region o (n*2^n) → y.val ∈ region o (n*2^n) → d.val ∈ region o (n*2^n) →
      |T c x y d-J (c.val-o) (x.val-o) (y.val-o) (d.val-o)| ≤ e) :
    |∑ c : ↥Λ, a (place n o c.val)*∑ x : ↥Λ, φ (place n o x.val)*∑ y : ↥Λ, ψ (place n o y.val)*∑ d : ↥Λ, b (place n o d.val)*T c x y d-
      ∑ c ∈ box (L*2^n), a (place n 0 c)*∑ x ∈ box (L*2^n), φ (place n 0 x)*∑ y ∈ box (L*2^n), ψ (place n 0 y)*
        ∑ d ∈ box (L*2^n), b (place n 0 d)*J c x y d| ≤
      e*(∑ d ∈ box (L*2^n), b (place n 0 d))*(∑ y ∈ box (L*2^n), ψ (place n 0 y))*(∑ x ∈ box (L*2^n), φ (place n 0 x))*
        ∑ c ∈ box (L*2^n), a (place n 0 c) :=
  window_close (J := fun c => ∑ x ∈ box (L*2^n), φ (place n 0 x)*∑ y ∈ box (L*2^n), ψ (place n 0 y)*
      ∑ d ∈ box (L*2^n), b (place n 0 d)*J c x y d) hw ha hr hL fun c hc =>
    window_close (J := fun x => ∑ y ∈ box (L*2^n), ψ (place n 0 y)*∑ d ∈ box (L*2^n), b (place n 0 d)*J (c.val-o) x y d) hw hφ hr hL
      fun x hx => window_close (J := fun y => ∑ d ∈ box (L*2^n), b (place n 0 d)*J (c.val-o) (x.val-o) y d) hw hψ hr hL
        fun y hy => window_close (J := J (c.val-o) (x.val-o) (y.val-o)) hw hb hr hL fun d hd => h c x y d hc hx hy hd

/-- The unit of the path word. -/
def pathUnit (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) : ℝ := (((2:ℝ)^n)^3)^4*(axial ν (2^n)*amplitude ν (2^n)^2)

/-- The full word of an arrival box between four windows. -/
def wordSum (S : Arrival) (n : ℕ) (a φ ψ b : Space → ℝ) : ℝ :=
  ∑ c : ↥S.box, a (place n S.o c.val)*∑ x : ↥S.box, φ (place n S.o x.val)*∑ y : ↥S.box, ψ (place n S.o y.val)*
    ∑ d : ↥S.box, b (place n S.o d.val)*residual (freeGraph betaChi_pos.le S.box) 1 (Pi.single c 1+double y) (Pi.single d 1+double x)

/-- The normalised volume of a window on the lattice. -/
def bulkOf (n L : ℕ) (f : Space → ℝ) : ℝ := (∑ x ∈ box (L*2^n), f (place n 0 x))/((2:ℝ)^n)^3

/-- The words of two large boxes agree. -/
theorem word_near (hν : IsFreeBoundaryState betaChi ν) (hS : S.Wide (Faithful ν) n) (hT : T.Wide (Faithful ν) n)
    (ha : Window a r) (hφ : Window φ r) (hψ : Window ψ r) (hb : Window b r) (hr : r ≤ L) (hL : L ≤ n) :
    wordSum S n a φ ψ b/pathUnit ν n ≤ wordSum T n a φ ψ b/pathUnit ν n+
      2*(((n:ℝ)+1)⁻¹*(bulkOf n L b*bulkOf n L ψ*bulkOf n L φ*bulkOf n L a)) := by
  have hA := Threshold.axial_pos hν (2^n)
  have hB := amplitude_pos hν (2^n)
  have hu : 0 < pathUnit ν n := by unfold pathUnit; positivity
  have h₁ := abs_le.mp (four_close (J := wordAt ν) hS ha hφ hψ hb hr hL fun c x y d hc hx hy hd => faithful_word hν hS hc hx hy hd)
  have h₂ := abs_le.mp (four_close (J := wordAt ν) hT ha hφ hψ hb hr hL fun c x y d hc hx hy hd => faithful_word hν hT hc hx hy hd)
  have h₃ : wordSum S n a φ ψ b ≤ wordSum T n a φ ψ b+2*(axial ν (2^n)*amplitude ν (2^n)^2/((n:ℝ)+1)*
      (∑ d ∈ box (L*2^n), b (place n 0 d))*(∑ y ∈ box (L*2^n), ψ (place n 0 y))*(∑ x ∈ box (L*2^n), φ (place n 0 x))*
        ∑ c ∈ box (L*2^n), a (place n 0 c)) := by
    have := h₁.2
    have := h₂.1
    unfold wordSum
    linarith only [h₁.2,h₂.1]
  refine (div_le_div_of_nonneg_right h₃ hu.le).trans_eq ?_
  rw [add_div]
  congr 1
  simp only [pathUnit,bulkOf]
  field_simp

/-- Four weights against a function of four sites. -/
def quad {I : Type} [Fintype I] (A Φ Ψ B : I → ℝ≥0∞) (F : I → I → I → I → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ c, A c*∑ x, Φ x*∑ y, Ψ y*∑ d, B d*F c x y d

theorem quad_mono {I : Type} [Fintype I] {A Φ Ψ B : I → ℝ≥0∞} {F H : I → I → I → I → ℝ≥0∞} (h : ∀ c x y d, F c x y d ≤ H c x y d) :
    quad A Φ Ψ B F ≤ quad A Φ Ψ B H :=
  Finset.sum_le_sum fun c _ => mul_le_mul_right (Finset.sum_le_sum fun x _ => mul_le_mul_right (Finset.sum_le_sum fun y _ =>
    mul_le_mul_right (Finset.sum_le_sum fun d _ => mul_le_mul_right (h c x y d) _) _) _) _

theorem quad_scale {I : Type} [Fintype I] (A Φ Ψ B : I → ℝ≥0∞) (C : ℝ≥0∞) (F : I → I → I → I → ℝ≥0∞) :
    quad A Φ Ψ B (fun c x y d => C*F c x y d) = C*quad A Φ Ψ B F := by
  simp only [quad,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem quad_add {I : Type} [Fintype I] (A Φ Ψ B : I → ℝ≥0∞) (F H : I → I → I → I → ℝ≥0∞) :
    quad A Φ Ψ B (fun c x y d => F c x y d+H c x y d) = quad A Φ Ψ B F+quad A Φ Ψ B H := by
  simp only [quad,mul_add,Finset.sum_add_distrib]

/-- The ring part of a word splits into the ring of the marks and the pair of the legs. -/
theorem quad_split {I : Type} [Fintype I] (A Φ Ψ B : I → ℝ≥0∞) (R P : I → I → ℝ≥0∞) :
    quad A Φ Ψ B (fun c x y d => R x y*P c d) = (∑ x, Φ x*∑ y, Ψ y*R x y)*∑ c, A c*∑ d, B d*P c d := by
  have h (c : I) : (∑ x, Φ x*∑ y, Ψ y*∑ d, B d*(R x y*P c d)) = (∑ x, Φ x*∑ y, Ψ y*R x y)*∑ d, B d*P c d := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc,Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [mul_assoc,Finset.mul_sum (a := R x y)]
    exact congrArg _ (Finset.sum_congr rfl fun d _ => mul_left_comm ..)
  simp only [quad,h]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => mul_left_comm ..

theorem quad_real {I : Type} [Fintype I] {A Φ Ψ B : I → ℝ} {F : I → I → I → I → ℝ} (hA : ∀ c, 0 ≤ A c) (hΦ : ∀ c, 0 ≤ Φ c)
    (hΨ : ∀ c, 0 ≤ Ψ c) (hB : ∀ c, 0 ≤ B c) (hF : ∀ c x y d, 0 ≤ F c x y d) :
    ENNReal.ofReal (∑ c, A c*∑ x, Φ x*∑ y, Ψ y*∑ d, B d*F c x y d) =
      quad (fun c => ENNReal.ofReal (A c)) (fun c => ENNReal.ofReal (Φ c)) (fun c => ENNReal.ofReal (Ψ c))
        (fun c => ENNReal.ofReal (B c)) fun c x y d => ENNReal.ofReal (F c x y d) := by
  have h₁ (c x y : I) : 0 ≤ ∑ d, B d*F c x y d := Finset.sum_nonneg fun d _ => mul_nonneg (hB d) (hF c x y d)
  have h₂ (c x : I) : 0 ≤ ∑ y, Ψ y*∑ d, B d*F c x y d := Finset.sum_nonneg fun y _ => mul_nonneg (hΨ y) (h₁ c x y)
  have h₃ (c : I) : 0 ≤ ∑ x, Φ x*∑ y, Ψ y*∑ d, B d*F c x y d := Finset.sum_nonneg fun x _ => mul_nonneg (hΦ x) (h₂ c x)
  rw [quad,ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (hA c) (h₃ c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.ofReal_mul (hA c),ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hΦ x) (h₂ c x)]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [ENNReal.ofReal_mul (hΦ x),ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hΨ y) (h₁ c x y)]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  rw [ENNReal.ofReal_mul (hΨ y),ENNReal.ofReal_sum_of_nonneg fun d _ => mul_nonneg (hB d) (hF c x y d)]
  exact congrArg _ (Finset.sum_congr rfl fun d _ => ENNReal.ofReal_mul (hB d))

/-- The reading with two marks as a sum over four sites. -/
theorem read_quad (M : Medium) (a φ ψ b : Space → ℝ) : M.read (M.spot a) [φ,ψ] b =
    quad (M.spot a) (M.mark φ) (M.mark ψ) (M.raw b) (through M.graph M.q) := load_two M.graph M.nonneg

/-- The ring of two marks in the units of the time. -/
def ringOf (M : Medium) (φ ψ : Space → ℝ) : ℝ≥0∞ :=
  ∑ x, M.mark φ x*∑ y, M.mark ψ y*ENNReal.ofReal (residual M.graph 1 (double y) (double x))

theorem word_quad (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (ha : ∀ x, 0 ≤ a x) (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x)
    (hb : ∀ x, 0 ≤ b x) : ENNReal.ofReal (wordSum S n a φ ψ b/pathUnit ν n) =
      quad ((medium hν n S hq).spot a) ((medium hν n S hq).mark φ) ((medium hν n S hq).mark ψ) ((medium hν n S hq).raw b)
        fun c x y d => ENNReal.ofReal (residual S.graph 1 (Pi.single c 1+double y) (Pi.single d 1+double x)) := by
  have hA := Threshold.axial_pos hν (2^n)
  have hB := amplitude_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  have h := quad_real (I := ↥S.box) (A := fun c => a (place n S.o c.val)/((((2:ℝ)^n)^3)^2*axial ν (2^n)))
    (Φ := fun c => φ (place n S.o c.val)/(((2:ℝ)^n)^3*amplitude ν (2^n))) (Ψ := fun c => ψ (place n S.o c.val)/(((2:ℝ)^n)^3*amplitude ν (2^n)))
    (B := fun c => b (place n S.o c.val)) (F := fun c x y d => residual S.graph 1 (Pi.single c 1+double y) (Pi.single d 1+double x))
    (fun c => div_nonneg (ha _) (by positivity)) (fun c => div_nonneg (hφ _) (by positivity)) (fun c => div_nonneg (hψ _) (by positivity))
    (fun c => hb _) fun c x y d => Bridge.Sector.residual_nonneg ..
  refine Eq.trans ?_ h
  congr 1
  rw [wordSum,pathUnit]
  simp only [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
  field_simp

theorem medium_word (M : Medium) (a φ ψ b : Space → ℝ) (hQ : M.q ≤ 1) : 4*M.read (M.spot a) [φ,ψ] b ≤
    quad (M.spot a) (M.mark φ) (M.mark ψ) (M.raw b)
      fun c x y d => ENNReal.ofReal (residual M.graph 1 (Pi.single c 1+double y) (Pi.single d 1+double x)) := by
  rw [read_quad,← quad_scale]
  exact quad_mono fun c x y d => through_le M.graph M.nonneg hQ c x y d

theorem medium_read (M : Medium) (a φ ψ b : Space → ℝ) (hQ : M.q = 1) : quad (M.spot a) (M.mark φ) (M.mark ψ) (M.raw b)
      (fun c x y d => ENNReal.ofReal (residual M.graph 1 (Pi.single c 1+double y) (Pi.single d 1+double x))) ≤
    4*M.read (M.spot a) [φ,ψ] b+ringOf M φ ψ*M.read (M.spot a) [] b := by
  rw [read_quad,hQ,← quad_scale]
  refine (quad_mono fun c x y d => word_through M.graph c x y d).trans ?_
  rw [quad_add]
  refine add_le_add_right (le_of_eq ?_) _
  rw [quad_split,Medium.read,List.map_nil,load,mass_nil,hQ]
  rfl

/-- At smaller radii four paths are at most the full word. -/
theorem read_word (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (hQ : S.q ≤ 1) (ha : ∀ x, 0 ≤ a x) (hφ : ∀ x, 0 ≤ φ x)
    (hψ : ∀ x, 0 ≤ ψ x) (hb : ∀ x, 0 ≤ b x) : 4*(medium hν n S hq).read ((medium hν n S hq).spot a) [φ,ψ] b ≤
      ENNReal.ofReal (wordSum S n a φ ψ b/pathUnit ν n) := by
  rw [word_quad hν hq ha hφ hψ hb]
  exact medium_word (medium hν n S hq) a φ ψ b hQ

/-- At full radii the word is at most four paths and the ring times the pair of the legs. -/
theorem word_read (hν : IsFreeBoundaryState betaChi ν) (ha : ∀ x, 0 ≤ a x) (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) (hb : ∀ x, 0 ≤ b x) :
    ENNReal.ofReal (wordSum T n a φ ψ b/pathUnit ν n) ≤
      4*(medium hν n (full T) (full_nonneg T)).read ((medium hν n (full T) (full_nonneg T)).spot a) [φ,ψ] b+
        ringOf (medium hν n (full T) (full_nonneg T)) φ ψ*
          (medium hν n (full T) (full_nonneg T)).read ((medium hν n (full T) (full_nonneg T)).spot a) [] b := by
  have h := word_quad (S := full T) (n := n) hν (full_nonneg T) ha hφ hψ hb
  exact h.le.trans (medium_read (medium hν n (full T) (full_nonneg T)) a φ ψ b rfl)

/-- The reading at smaller radii in one box against the reading at full radii in another box. -/
theorem read_near (hν : IsFreeBoundaryState betaChi ν) (hS : S.Wide (Faithful ν) n) (hT : T.Wide (Faithful ν) n) (hq : 0 ≤ S.q) (hQ : S.q ≤ 1)
    (ha : Window a r) (hφ : Window φ r) (hψ : Window ψ r) (hb : Window b r) (hr : r ≤ L) (hL : L ≤ n) :
    4*(medium hν n S hq).read ((medium hν n S hq).spot a) [φ,ψ] b ≤
      4*(medium hν n (full T) (full_nonneg T)).read ((medium hν n (full T) (full_nonneg T)).spot a) [φ,ψ] b+
        ringOf (medium hν n (full T) (full_nonneg T)) φ ψ*
          (medium hν n (full T) (full_nonneg T)).read ((medium hν n (full T) (full_nonneg T)).spot a) [] b+
            ENNReal.ofReal (2*(((n:ℝ)+1)⁻¹*(bulkOf n L b*bulkOf n L ψ*bulkOf n L φ*bulkOf n L a))) := by
  refine (read_word hν hq hQ ha.nonneg hφ.nonneg hψ.nonneg hb.nonneg).trans ?_
  refine (ENNReal.ofReal_le_ofReal (word_near hν hS hT ha hφ hψ hb hr hL)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  exact word_read hν ha.nonneg hφ.nonneg hψ.nonneg hb.nonneg

/-- The ring is additive and monotone in the first mark. -/
theorem ring_mono (M : Medium) {φ φ' ψ ψ' : Space → ℝ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h₁ : ∀ x, φ' x ≤ C*φ x) (h₂ : ∀ x, ψ' x ≤ D*ψ x) :
    ringOf M φ' ψ' ≤ ENNReal.ofReal C*ENNReal.ofReal D*ringOf M φ ψ := by
  have hm {φ φ' : Space → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, φ' x ≤ C*φ x) (x : M.I) : M.mark φ' x ≤ ENNReal.ofReal C*M.mark φ x := by
    have := M.volume_pos
    have := M.time_pos
    rw [Medium.mark,Medium.mark,← ENNReal.ofReal_mul hC,← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h _) (by positivity))
  rw [ringOf,ringOf,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  refine (mul_le_mul' (hm hC h₁ x) (Finset.sum_le_sum fun y _ => mul_le_mul_left (hm hD h₂ y) _)).trans_eq ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
