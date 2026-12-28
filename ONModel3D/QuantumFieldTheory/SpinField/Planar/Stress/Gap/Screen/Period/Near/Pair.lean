module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Sign

/-!
# A short displacement between two transverse layers

In the central lattice chart, each two-bond current is the sum of
two chart currents. The loss of one lattice unit in their separation
is absorbed by the additive constant in the two-point bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Near

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {L R s k n : ℕ} {A B C ε : ℝ}

def lift (z : Grid.B L) (t : ℤ) : Site := z.val + Pi.single 0 t

theorem time_lift (z : Grid.B L) (t : ℤ) : lift z t 0 = t := by
  simp [lift,Grid.flat]

theorem site_lift (z : Grid.B L) (t : ℤ) :
    Grid.site L (lift z t) = ((t : Time L),z) := by
  have h : Grid.dropTime (lift z t) = z.val := by
    rw [Grid.dropTime,time_lift,lift,add_sub_cancel_right]
  simp [Grid.site,time_lift,Grid.transverse,h,z.property]

theorem lift_mem {z : Grid.B L} (hz : z.val ∈ box (4*R))
    {t : ℤ} (h₁ : -(8*(R:ℤ)) ≤ t) (h₂ : t ≤ 8*(R:ℤ)) :
    lift z t ∈ box (8*R) := by
  rw [box_mem_iff]
  intro i
  by_cases h : i = 0
  · subst i
    rw [time_lift]
    omega
  have hz' := (box_mem_iff _ _).mp hz i
  rw [lift,Pi.add_apply,Pi.single_eq_of_ne h,add_zero]
  omega

theorem time_separation (z w : Grid.B L) {t u : ℤ}
    (h : (s:ℤ) ≤ 1 + (u - t)) :
    (s:ℝ) ≤ 1 + dist (lift z t) (lift w u) := by
  refine le_trans ?_ (add_le_add le_rfl (dist_le_pi_dist _ _ 0))
  rw [time_lift,time_lift,Int.dist_eq,abs_sub_comm]
  exact (show (s:ℝ) ≤ 1 + ((u:ℝ) - t) by exact_mod_cast h).trans
    (add_le_add le_rfl (le_abs_self _))

theorem lift_next (z : Grid.B L) (t : ℤ) :
    lift z t + Pi.single 0 1 = lift z (t+1) := by
  rw [lift,lift,add_assoc,Pi.single_add]

theorem lift_current (z : Grid.B L) (t : ℤ) :
    Local.lifted (Grid.site L) 0 (lift z t) =
    current betaChi (t : Time L) z := by
  funext σ
  rw [Local.lifted,lift_next,site_lift,site_lift,Int.cast_add,Int.cast_one]
  rfl

def J (z : Grid.B L) (t : ℤ) := Local.lifted (Grid.site L) 0 (lift z t)

theorem D_lift (z : Grid.B L) (t : ℤ) (σ : SpinTable L (Grid.B L)) :
    D betaChi (t : Time L) z σ = J z (t-1) σ + J z t σ := by
  rw [J,J,lift_current,lift_current,Int.cast_sub,Int.cast_one,D]

theorem continuous_J (z : Grid.B L) (t : ℤ) : Continuous (J z t) :=
  continuous_const.mul (XY.continuous_im.comp
    ((continuous_apply _).div' (continuous_apply _)))

def active (L R : ℕ) : Finset (Grid.B L) :=
  Finset.univ.filter fun z => z.val ∈ box (4*R)

theorem active_mem {z : Grid.B L} : z ∈ active L R ↔ z.val ∈ box (4*R) := by
  simp [active]

theorem active_card (hr : 0 < R) (L : ℕ) :
    ((active L R).card:ℝ) ≤ (9 * (R:ℝ))^2 := by
  let I := Finset.Icc (- (4*(R:ℤ))) (4*(R:ℤ))
  have hi : (active L R).card ≤ (I ×ˢ I).card := by
    refine Finset.card_le_card_of_injOn (fun z => (z.val 1,z.val 2)) ?_ ?_
    · intro z hz
      have hh := (box_mem_iff _ _).mp (active_mem.mp hz)
      rw [Finset.mem_coe,Finset.mem_product]
      simpa only [I, Finset.mem_Icc, Nat.cast_mul, Nat.cast_ofNat] using And.intro (hh 1) (hh 2)
    · intro z _ w _ he
      have hh := Prod.mk.inj he
      apply Subtype.ext
      funext i
      fin_cases i
      · exact (Grid.flat z).trans (Grid.flat w).symm
      · exact hh.1
      · exact hh.2
  have h : I.card ≤ 9*R := by unfold I; rw [Int.card_Icc]; omega
  rw [Finset.card_product] at hi
  have he : (active L R).card ≤ (9*R)^2 := by
    rw [sq]
    exact hi.trans (Nat.mul_le_mul h h)
  exact_mod_cast he

theorem mass {a : Grid.B L → ℝ} (hr : 0 < R) (hc : 0 ≤ C)
    (ha : ∀ z, |a z| ≤ C) (hs : ∀ z, z.val ∉ box (4*R) → a z = 0) :
    (∑ z, |a z|) ≤ (9*(R:ℝ))^2 * C := by
  rw [← Finset.sum_subset (Finset.subset_univ (active L R))
    (fun z _ hz => (congrArg abs (hs z (fun h => hz (active_mem.mpr h)))).trans abs_zero)]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun z _ => ha z)).trans (by
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (active_card hr L) hc)

variable [NeZero L]

def test (L : ℕ) [NeZero L] := weight L (Grid.u L) (Grid.v L) betaChi

def Control (L : ℕ) [NeZero L] (R : ℕ) (B A : ℝ) : Prop :=
  ∀ x ∈ box (8*R), ∀ y ∈ box (8*R),
    |Twist.average (test L) (fun σ => Local.lifted (Grid.site L) 0 x σ *
      Local.lifted (Grid.site L) 0 y σ)| ≤ B * A^2 / (1 + dist x y)^4

abbrev Samples (L : ℕ) := SpinTable L (Grid.B L) → ℝ

theorem avg_add {X Y : Samples L} (hx : Continuous X) (hy : Continuous Y) :
    Twist.average (test L) (fun σ => X σ + Y σ) =
      Twist.average (test L) X + Twist.average (test L) Y := by
  have ht : Continuous (test L) := Twist.continuous_graphWeight _ _ _
  have hi {F : Samples L} (hf : Continuous F) :
      Integrable (fun σ => F σ * test L σ) (XY.product _) :=
    (hf.mul ht).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [Twist.average,add_mul,integral_add (hi hx) (hi hy),add_div]

theorem entry (hc : Control L R B A) (hb : 0 ≤ B)
    (hs : 3 ≤ s) (hsR : 32*s ≤ R) {z w : Grid.B L}
    (hz : z.val ∈ box (4*R)) (hw : w.val ∈ box (4*R))
    {t u : ℤ} (ht : -1 ≤ t ∧ t ≤ 0)
    (hu : (s:ℤ)-1 ≤ u ∧ u ≤ (s:ℤ)) :
    |Twist.average (test L) (fun σ => J z t σ * J w u σ)| ≤ B * A^2 / (s:ℝ)^4 := by
  have hd := time_separation z w (t := t) (u := u) (s := s) (by omega)
  have hp : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  exact (hc _ (lift_mem (t := t) hz (by omega) (by omega))
    _ (lift_mem (t := u) hw (by omega) (by omega))).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hp.le hd 4))

theorem pair_bound (hc : Control L R B A) (hb : 0 ≤ B)
    (hs : 3 ≤ s) (hsR : 32*s ≤ R) {z w : Grid.B L}
    (hz : z.val ∈ box (4*R)) (hw : w.val ∈ box (4*R)) :
    |pair (Grid.u L) (Grid.v L) betaChi (0:Time L) (s:Time L) z w| ≤
      4 * (B * A^2 / (s:ℝ)^4) := by
  have h₀ (σ : SpinTable L (Grid.B L)) :
      D betaChi 0 z σ = J z (-1) σ + J z 0 σ := by
    simpa only [Int.cast_zero,zero_sub] using D_lift z 0 σ
  have h₁ (σ : SpinTable L (Grid.B L)) :
      D betaChi (s:Time L) w σ = J w ((s:ℤ)-1) σ + J w s σ := by
    simpa only [Int.cast_natCast] using D_lift w s σ
  change |-(Twist.average (test L) (fun σ => D betaChi 0 z σ * D betaChi (s:Time L) w σ))| ≤ _
  simp only [abs_neg,h₀,h₁,add_mul,mul_add]
  have hi (t u : ℤ) : Continuous (fun σ => J z t σ * J w u σ) :=
    (continuous_J z t).mul (continuous_J w u)
  rw [avg_add ((hi _ _).fun_add (hi _ _)) ((hi _ _).fun_add (hi _ _)),
    avg_add (hi _ _) (hi _ _),avg_add (hi _ _) (hi _ _)]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  rw [show 4 * (B * A^2 / (s:ℝ)^4) =
    ((B * A^2 / (s:ℝ)^4) + B * A^2 / (s:ℝ)^4) +
      ((B * A^2 / (s:ℝ)^4) + B * A^2 / (s:ℝ)^4) by ring]
  exact add_le_add
    (add_le_add (entry hc hb hs hsR hz hw (by omega) (by omega))
      (entry hc hb hs hsR hz hw (by omega) (by omega)))
    (add_le_add (entry hc hb hs hsR hz hw (by omega) (by omega))
      (entry hc hb hs hsR hz hw (by omega) (by omega)))

/-! ## Summing on transverse faces -/

def factor (k : ℕ) (B C : ℝ) := 4 * B * C^2 * (9*(k:ℝ))^4

theorem bound (hc : Control L R B A) (hb : 0 ≤ B) (hC : 0 ≤ C)
    (hs : 3 ≤ s) (hk : R ≤ k*s) (hsR : 32*s ≤ R)
    {a b : Grid.B L → ℝ} (ha : ∀ z, |a z| ≤ C) (hb' : ∀ z, |b z| ≤ C)
    (ha₀ : ∀ z, z.val ∉ box (4*R) → a z = 0)
    (hb₀ : ∀ z, z.val ∉ box (4*R) → b z = 0) :
    |K (Grid.u L) (Grid.v L) betaChi (s:Time L) a b| ≤ factor k B C * A^2 := by
  have hr : 0 < R := by omega
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  let G := 4 * (B * A^2 / (s:ℝ)^4)
  have hg : 0 ≤ G := by unfold G; positivity
  have h : |K (Grid.u L) (Grid.v L) betaChi (s:Time L) a b| ≤
      (∑ z, |a z|) * (∑ w, |b w|) * G := by
    rw [K_sum,Finset.sum_mul,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [abs_mul,abs_mul]
    by_cases hz : z.val ∈ box (4*R)
    · by_cases hw : w.val ∈ box (4*R)
      · exact mul_le_mul_of_nonneg_left (pair_bound hc hb hs hsR hz hw) (by positivity)
      simp [hb₀ w hw]
    simp [ha₀ z hz]
  have hm : (9*(R:ℝ))^2 * C ≤ (9*((k:ℝ)*s))^2 * C :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)) 2) hC
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul
    ((mass hr hC ha ha₀).trans hm) ((mass hr hC hb' hb₀).trans hm)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hg).trans_eq ?_)
  unfold factor G
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Near
end
