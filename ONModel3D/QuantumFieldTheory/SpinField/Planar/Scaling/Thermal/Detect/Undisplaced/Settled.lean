module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Settle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Settled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The estimate for one change of net holds for every fine design of
large depth. It needs exponential separation at the scale of the mesh
and, for each fixed net fraction, the rotation symmetry of the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open scoped Topology

/-- Along each realization the tables of one order have controlled small
motions at all lengths comparable with the mesh. The order is large and
fixed before the realization. -/
def Rotated (S : LatticeFamily) (K : Set (FieldLaw 2)) (W : Grid.Window) (k : ℕ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∃ D : ℝ, ∀ c : ℝ, 0 < c →
    ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing), Realization S b a z Q →
      ∀ᶠ i in atTop, ∀ R : ℝ, c * meshRadius (a i) ≤ R → R ≤ 4 * meshRadius (a i) →
        Detect.Mesh.Chain.Report.Schedule (b i) (XY.freeState (b i)) W k R D L

private theorem fraction_log (j : ℕ) : Real.log (1 / fraction j) = j * Real.log 2 := by
  rw [fraction,one_div,inv_inv,Real.log_pow]

private theorem log_tendsto : Tendsto (fun j : ℕ => 1 + Real.log (1 / fraction j)) atTop atTop := by
  simp only [fraction_log]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))

private theorem depth_le {A s t : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    Mesh.depth A t ≤ Mesh.depth A s := by
  have h₀ : 0 < t := hs.trans_le hst
  refine Real.rpow_le_rpow ?_ ?_ hA
  · linarith only [Real.log_nonneg ((one_le_div h₀).mpr ht)]
  · linarith only [Real.log_le_log (by positivity) (one_div_le_one_div_of_le hs hst)]

private theorem small {A γ ρ : ℝ} (hρ : 0 < ρ) (h : 1 < A * γ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (-(ρ * (1 + Real.log (1 / fraction j)) ^ (A * γ))) ≤
      fraction j ^ (3+1 : ℝ) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp log_tendsto
  filter_upwards [ht.eventually_ge_atTop (4/ρ),log_tendsto.eventually_ge_atTop 1] with j hj h₁
  let x := 1 + Real.log (1 / fraction j)
  have hx : 0 < x := zero_lt_one.trans_le h₁
  have hf := fraction_pos j
  have hj' : 4 ≤ ρ * x ^ (A*γ-1) := (div_le_iff₀' hρ).mp hj
  have he : x ^ (A*γ) = x ^ (A*γ-1) * x := by
    rw [← Real.rpow_add_one hx.ne',sub_add_cancel]
  have hl : Real.log (fraction j) = 1 - x := by
    unfold x
    rw [one_div,Real.log_inv]
    ring
  rw [Real.rpow_def_of_pos hf,hl,Real.exp_le_exp]
  change -(ρ * x ^ (A*γ)) ≤ _
  rw [he]
  nlinarith only [hj',hx]

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {D a P θ γ c C : ℝ}

theorem settled_of_uniform (d : Design) (ha : 0 < a) (hP : 1 ≤ P) (hθ : 0 < θ)
    (hu : Detect.Mesh.Root.Block.Uniform d.window d.k d.height a P θ)
    (hr : Rotated S K d.window d.k) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (hrev : Detect.ReverseMoment γ c C) (hA : 1 < d.A * γ) :
    ∃ H : ℝ, 0 ≤ H ∧ d.Settled S K H 0 1 := by
  have hA₀ : 0 < d.A := lt_of_le_of_ne d.hA fun h => by
    rw [← h,zero_mul] at hA
    exact not_lt_of_ge zero_le_one hA
  obtain ⟨ℓ₀,M₀,B,hB,hs⟩ := Detect.Mesh.Root.Nets.settled_on d.window_even d.hk ha hP hu
    hγ hγ' hc hC hr
  refine ⟨B,hB,?_⟩
  have hρ : 0 < Heat.rate γ c (a/2/2) := Heat.rate_pos hc (half_pos (half_pos ha))
  have hlow : Tendsto (fun j : ℕ => Mesh.depth d.A (fraction j)) atTop atTop :=
    (tendsto_rpow_atTop hA₀).comp log_tendsto
  have hhigh : Tendsto (fun j : ℕ => Mesh.depth d.A (fraction j / 2)) atTop atTop :=
    tendsto_atTop_mono (fun j => depth_le d.hA (half_pos (fraction_pos j))
      (half_le_self (fraction_pos j).le) (fraction_le j)) hlow
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp hrev
  filter_upwards [hhigh.eventually hs,hlow.eventually_ge_atTop M₀,small hρ hA,
    log_tendsto.eventually_ge_atTop (1 + Real.log 2 / ((5/4 : ℝ) ^ d.A⁻¹ - 1))]
    with j ⟨L,⟨D,hrot⟩,hL⟩ hj hexp hlog
  have hf := fraction_pos j
  intro Q hQ b s₀ z h
  have hmesh := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (meshRadius_tendsto h.fine)
  filter_upwards [hrot (fraction j / 2) (half_pos hf) Q hQ b s₀ z h,
    hmesh.eventually_ge_atTop (max ℓ₀ r₀ / (fraction j / 2)),
    h.mass.eventually_le_const (by positivity : 0 < θ/4),
    Tendsto.eventually_le_const zero_lt_one h.fine] with i hi hm hmass h1
  intro s n m hadj hsn hn hn' N hN p
  let β : Length.Band := b i
  let R : ℝ := meshRadius (s₀ i)
  have hrow := Detect.Row.of_band β
  have hR : 0 < R := Nat.cast_pos.mpr (meshRadius_pos _)
  have hle : R ≤ n := Nat.cast_le.mpr hn
  have hle' : (n:ℝ) ≤ 2 * R := by unfold R; exact_mod_cast hn'
  have hcmp := hN.scales.comparable
  have hlen : N.length false = n * fraction j := by rw [hN.scales.coarse,Mesh.length,hsn]
  have hlo : fraction j * R ≤ N.length false := by
    rw [hlen,mul_comm]
    exact mul_le_mul_of_nonneg_right hle hf.le
  have hhi : N.length false ≤ 2 * R := by
    rw [hlen]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (fraction_le j)).trans hle'
  have hlow' (t) : fraction j / 2 * R ≤ N.length t := by
    cases t
    · linarith only [hlo,mul_pos hf hR]
    · linarith only [hlo,hcmp false true]
  have hup (t) : N.length t ≤ 4 * R := by
    cases t
    · linarith only [hhi,hR]
    · linarith only [hhi,hcmp true false]
  have hsch (t) : Detect.Mesh.Chain.Report.Schedule β (XY.freeState β) d.window N.k
      (N.length t) D L := by
    rw [hN.count]
    exact hi _ (hlow' t) (hup t)
  have hs₁ : fraction j / 2 ≤ s m := by linarith only [hadj.close,hsn]
  have hs₂ : s m ≤ fraction j := hsn ▸ hadj.decrease
  have hM₁ := depth_le d.hA hadj.fine hs₂ (fraction_le j)
  have hM₂ := depth_le d.hA (half_pos hf) hs₁ (hs₂.trans (fraction_le j))
  have hratio := Nets.depth_ratio_of_lt hadj hA₀ (by norm_num : (1:ℝ) < 5/4)
    (by rw [hsn]; linarith only [hlog])
  have hbig := (div_le_iff₀ (half_pos hf)).mp hm
  have hmax (t) : max ℓ₀ r₀ ≤ N.length t := (hbig.trans_eq (mul_comm _ _)).trans (hlow' t)
  have hinv : R ≤ (s₀ i).val⁻¹ := by
    rw [← one_div,le_div_iff₀ (s₀ i).property]
    exact meshRadius_mul_le_one h1
  have hmn := m_nonneg (Length.in_band β.property)
  have hcut (t) : N.length t * Thermal.m β ≤ θ := by
    refine (mul_le_mul_of_nonneg_right ((hup t).trans
      (mul_le_mul_of_nonneg_left hinv (by norm_num))) hmn).trans ?_
    change (s₀ i).val⁻¹ * Thermal.m β ≤ θ/4 at hmass
    linarith only [hmass]
  have hbr := hN.breadth_eq
  have hpos := hN.reach_pos
  have hbr' : r₀ ≤ d.breadth s m := by
    have h₀ : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
    have h₂ : (r₀ : ℝ) ≤ N.reach := by
      linarith only [h₀,N.covers true,(le_max_right ℓ₀ (r₀:ℝ)).trans (hmax true),N.length_pos true]
    have h₃ : r₀ ≤ N.reach := Nat.cast_le.mp h₂
    omega
  have key := hL (Mesh.depth d.A (s m)) (hj.trans hM₁) hM₂ β (XY.freeState β) hrow N hN.count
    hN.height d.hA hN.scales rfl hratio
    (fun t => ⟨(le_max_left _ _).trans (hmax t),hcut t⟩) D hsch (d.breadth s m)
    (by omega) (by omega) (hr₀ _ hbr' β _ hrow) p
  rw [Mirror.prediction_eq,Real.rpow_zero,mul_one]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB (by
    have := hN.length_pos
    positivity)))
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hρ.le))) hexp
  have hx : 0 ≤ 1 + Real.log (1 / fraction j) := by
    linarith only [Real.log_nonneg ((one_le_div hf).mpr (fraction_le j))]
  rw [Real.rpow_mul hx]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hx _) hM₁ hγ.le

/-- The threshold for the local estimate and the least depth exponent
precede the design. -/
theorem settled_of_local (S : LatticeFamily) (K : Set (FieldLaw 2)) :
    ∃ ξ γ : ℝ, 0 < ξ ∧ 0 < γ ∧ ∀ (d : Design) {m θ : ℝ}, 0 < d.height → d.height ≤ m → 20 ≤ m →
      0 < θ → Detect.Mesh.Root.Block.LocalEstimate d.k d.window d.height m ξ θ →
      Rotated S K d.window d.k → 1 < d.A * γ → ∃ H : ℝ, 0 ≤ H ∧ d.Settled S K H 0 1 := by
  obtain ⟨ξ,hξ,hu⟩ := Detect.Mesh.Root.Block.uniform Current.bounded_twist
  obtain ⟨γ,c,C,hγ,hγ',hc,hC,hrev⟩ := Detect.reverseMoment Current.bounded_twist
  refine ⟨ξ,γ,hξ,hγ,?_⟩
  intro d m θ hD hDm hm hθ hl hr hA
  obtain ⟨P,hP,ha,h⟩ := hu hD hDm hm hl
  exact d.settled_of_uniform ha hP hθ h hr hγ hγ' hc hC hrev hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
