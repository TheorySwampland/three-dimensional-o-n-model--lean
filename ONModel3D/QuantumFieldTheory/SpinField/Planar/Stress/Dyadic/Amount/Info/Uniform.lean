module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Sector
import ONModel3D.StatisticalMechanics.GibbsLimit

/-!
# From a single pinned block to a protected family

The threshold on the expected single-block discrepancy precedes
the choice of system parameters and windows. Two extra local
observables do not require a new choice of parameters.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior


section

variable {C m ℓ M R : ℝ} {L n b d : ℕ}

def span (m : ℝ) : ℝ := 786432 * m

def rate (m : ℝ) : ℝ := Probe.decay / 2 / span m

def price (C : ℝ) (d : ℕ) : ℝ :=
  2 * (189 : ℝ)^3 * (Real.exp Probe.charge + 2 * (Real.exp (2 * d) * C))

theorem span_pos (hm : 0 < m) : 0 < span m := by unfold span; positivity

theorem rate_pos (hm : 0 < m) : 0 < rate m :=
  div_pos (half_pos Probe.decay_pos) (span_pos hm)

theorem price_pos (hC : 0 < C) (d : ℕ) : 0 < price C d := by
  unfold price
  positivity

theorem rounded_width (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    m * ℓ ≤ width ⌊m * ℓ⌋₊ ∧ (width ⌊m * ℓ⌋₊ : ℝ) ≤ 3 * m * ℓ := by
  have ha := one_le_mul_of_one_le_of_one_le hm hℓ
  have hf := Nat.floor_le ((zero_le_one.trans ha) : 0 ≤ m * ℓ)
  have hg := Nat.lt_floor_add_one (m * ℓ)
  simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor <;> linarith only [ha,hf,hg]

structure Spans (m M R : ℝ) (L : ℕ) : Prop where
  ample : 1000 * (width L : ℝ) ≤ R
  below : M / span m ≤ count L R
  above : (count L R : ℝ) ≤ 4 * M

theorem spans (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hM : 1000 * span m ≤ M)
    (hR : M * ℓ / 131072 ≤ R) (hR' : R ≤ 4 * M * ℓ) :
    Spans m M R ⌊m * ℓ⌋₊ := by
  let t := ⌊m * ℓ⌋₊
  have hx := rounded_width hm hℓ
  have ht : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hn : 0 < m := zero_lt_one.trans_le hm
  have hz : 1000 * (width t : ℝ) ≤ R := by
    have h := mul_le_mul_of_nonneg_right hM ht.le
    unfold span at h
    change m * ℓ ≤ (width t : ℝ) ∧ (width t : ℝ) ≤ 3 * m * ℓ at hx
    linarith only [h,hx.2,hR]
  obtain ⟨hu,hl,hg⟩ := count_bounds hz
  refine ⟨hz,?_,?_⟩
  · have hk : 1 ≤ (count t R : ℝ) := by exact_mod_cast (show 1 ≤ count t R by omega)
    apply (div_le_iff₀ (span_pos hn)).mpr
    apply le_of_mul_le_mul_right _ ht
    have hp := mul_le_mul_of_nonneg_left hx.2
      (by positivity : 0 ≤ (count t R : ℝ) + 1)
    have hy := mul_le_mul_of_nonneg_right hk (mul_pos hn ht).le
    unfold span
    linarith only [hg,hp,hy,hR]
  · apply le_of_mul_le_mul_right _ ht
    have h := (le_mul_of_one_le_left ht.le hm).trans hx.1
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (hl.trans hR')

theorem price_bound (hC : 0 < C) (hM : 1 ≤ M) (hb : b ≤ d)
    (hl : M / span m ≤ n) (hu : (n : ℝ) ≤ 4 * M) :
    averagePrice C b n ≤ price C d * M ^ (3 : ℝ) * Real.exp (-(rate m * M)) := by
  have hd := Probe.decay_pos
  let E := Real.exp (Probe.decay / 2 * n)
  let t := (shell n).card
  have hn : 0 ≤ M := zero_le_one.trans hM
  have ht : (t : ℝ) ≤ (189 : ℝ)^3 * M^3 := by
    rw [← mul_pow]
    refine (show ((shell n).card : ℝ) ≤ ((40*n + 29:ℕ) : ℝ)^3 by
      exact_mod_cast shell_card n).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hu,hM]
  have h₁ : 1 ≤ E := Real.one_le_exp (by positivity)
  have he : 0 ≤ E := zero_le_one.trans h₁
  have h₂ : Real.exp (2 * b) ≤ Real.exp (2 * d) :=
    Real.exp_le_exp.mpr (by gcongr)
  have h₃ : Real.exp (-(Probe.decay * n)) * E ≤ Real.exp (-(rate m * M)) := by
    unfold E rate
    rw [← Real.exp_add,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left hl (half_pos hd).le
    have eq : Probe.decay / 2 / span m * M = Probe.decay / 2 * (M / span m) := by ring
    rw [eq]
    linarith only [h]
  have hpow : M ^ (3 : ℝ) = M ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast M 3
  unfold averagePrice price
  rw [hpow]
  calc
    _ ≤ 2 * Real.exp (-(Probe.decay * n)) *
        ((t : ℝ) * Real.exp Probe.charge * E +
          2 * (t * (Real.exp (2 * d) * C * E))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_right (by positivity) h₁) ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hC.le) he)
        (Nat.cast_nonneg _)) zero_le_two
    _ = 2 * (t : ℝ) * (Real.exp Probe.charge + 2 * (Real.exp (2 * d) * C)) *
        (Real.exp (-(Probe.decay * n)) * E) := by ring
    _ ≤ 2 * ((189 : ℝ)^3 * M^3) * (Real.exp Probe.charge + 2 * (Real.exp (2 * d) * C)) *
        Real.exp (-(rate m * M)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht zero_le_two) (by positivity)) h₃
        (by positivity) (by positivity)
    _ = _ := by ring


end

variable {ν : Grid.Law} {W : Grid.Window} {k : ℕ} {m D C ε ξ : ℝ}

private theorem uniform_aux (hν : IsFreeBoundaryState betaChi ν)
    (hc : Probe.Exceptions ε C) (hs : SparseControl ν ε ξ)
    (hD : 0 < D) (hdm : D ≤ m) (hm : 20 ≤ m)
    (he : LocalEstimate ν k W D m ξ) :
    Uniform ν W k D (rate m) (max 1 (price C additional)) := by
  obtain ⟨ℓ₀,hℓ₀⟩ := eventually_atTop.1 he
  refine ⟨ℓ₀,max 1 (1000 * span m),?_⟩
  intro M hM I _ N hk hd r ω b hℓ j T S c R hR hR' h A B hA hB
  have h₁ : 1 ≤ m := by linarith only [hm]
  have h₂ : 1 ≤ N.length b := by linarith [N.length_four b]
  have hr := spans h₁ h₂ (le_trans (le_max_right _ _) hM) hR hR'
  have hw := (rounded_width h₁ h₂).1
  have hb := (mul_le_mul_of_nonneg_right hm (N.length_pos b).le).trans hw
  obtain ⟨bad,U,hbad,f⟩ := h.display hb hr.ample
  have hx : N.length b * N.D ≤ width ⌊m * N.length b⌋₊ := by
    rw [hd,mul_comm]
    exact (mul_le_mul_of_nonneg_right hdm (N.length_pos b).le).trans hw
  have hp : A ⊆ region c ⌊m * N.length b⌋₊ (core (count ⌊m * N.length b⌋₊ R)) :=
    fun x hx => core_contains hr.ample c (hA x hx)
  have hq : Disjoint B (region c ⌊m * N.length b⌋₊ (interior (count ⌊m * N.length b⌋₊ R))) :=
    Finset.disjoint_left.mpr fun x hx =>
      fun hm => outside_interior hr.ample c (not_le.mpr (hB x hx)) hm
  have h₃ : 0 < N.D := hd.symm ▸ hD
  have hl := f.average (free_isGibbs hν) hc hs hp hq h₃ hx
    (fun v hv hv' => hℓ₀ (N.length b) hℓ N hk hd r ω b rfl j (U v) c v (f.coverage v hv hv'))
  have h₄ : 1 ≤ M := (le_max_left _ _).trans hM
  refine hl.trans ((price_bound hc.positive h₄ hbad hr.below hr.above).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans h₄) _))
    (Real.exp_pos _).le

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {k : ℕ} {W : Grid.Window} {D m : ℝ},
      0 < D → D ≤ m → 20 ≤ m → LocalEstimate ν k W D m ξ →
      ∃ a P : ℝ, 0 < a ∧ 1 ≤ P ∧ Uniform ν W k D a P ∧ Nets.SectorBound ν W k D a P 3 := by
  obtain ⟨ε,C,hc⟩ := Probe.exceptions
  obtain ⟨ξ,hξ,hs⟩ := sparseControl hν ht hc.small
  refine ⟨ξ,hξ,?_⟩
  intro k W D m hD hdm hm he
  have h := uniform_aux hν hc hs hD hdm hm he
  exact ⟨rate m,_,rate_pos (hD.trans_le hdm),le_max_left _ _,h,h.sector⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
