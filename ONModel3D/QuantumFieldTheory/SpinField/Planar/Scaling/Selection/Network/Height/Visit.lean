module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Contract
import Mathlib.Tactic.NormNum

/-! A single neighbourhood of the law and a single late threshold serve
every bounded lattice input. The templates may be chosen freely as long
as their prices, their Gram channel and the exterior rows converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low invert)
open Eliminate.Wall (Test Outer row channel erase erase_price)
open scoped Topology Ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ A C D K q b : ℝ} {a : ℕ → Spacing}
    {κ : Type} [Fintype κ]

variable [FiniteDimensional ℝ (low Q Δ q)]
    (e : OrthonormalBasis κ ℝ (low Q Δ q))

/-- All bounds are in the prediction at the wall of the input. No bound
on the size of the input itself is used. -/
structure Effective (ν : ProbabilityMeasure (SpinConfiguration 2)) (A C b : ℝ)
    (B i : ℕ) (F : κ → Test i) (G : κ → Outer) : Prop where
  columns : ∑ j, prediction (F j).val i ≤ A
  unit : IsUnit (channel e ν F G)
  inverse : ‖(channel e ν F G)⁻¹ʳ‖ ≤ 2
  rows : ∀ X : Test i, prediction X.val i ≤ 1 → ‖row e ν i G X‖ ≤ 2*C+1
  step : ∀ X : Test i, prediction (erase e ν F G X).val (B*i) ≤
    (B:ℝ)^(-b) * prediction X.val i

private theorem homogeneous {i : ℕ} {f : Test i → ℝ} {c : ℝ}
    (hs : ∀ (t : ℝ) (X : Test i), f (t • X) = |t| * f X)
    (h : ∀ X : Test i, prediction X.val i ≤ 1 → f X ≤ c) (X : Test i) :
    f X ≤ c * prediction X.val i := by
  let a := prediction X.val i
  have ht : Tendsto id (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (ht.const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hx : prediction X.val i < t := ht'
  have hp := (prediction_nonneg X.val i).trans_lt hx
  have hh := h (t⁻¹ • X) (by
    rw [Submodule.coe_smul_of_tower,prediction_smul,abs_of_pos (inv_pos.mpr hp)]
    exact (inv_mul_le_iff₀ hp).mpr (by simpa only [mul_one] using hx.le))
  rw [hs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm t] at hh
  exact hh

variable {e} {i B : ℕ} {F : κ → Test i} {G : κ → Outer}

theorem Effective.row_le (h : Effective e ν A C b B i F G) (X : Test i) :
    ‖row e ν i G X‖ ≤ (2*C+1) * prediction X.val i :=
  homogeneous (f := fun X => ‖row e ν i G X‖)
    (fun t X => by rw [map_smul,norm_smul,Real.norm_eq_abs]) h.rows X

theorem Effective.last (h : Effective e ν A C b B i F G) (X : Test i) :
    prediction (erase e ν F G X).val i ≤ (1 + (2*(2*C+1))*A)*prediction X.val i :=
  homogeneous (f := fun X => prediction (erase e ν F G X).val i)
    (fun t X => by rw [map_smul,Submodule.coe_smul_of_tower,prediction_smul])
    (fun X hx => erase_price e h.columns h.inverse hx (h.rows X hx)) X

variable (e)

/-- The ratio is selected before the exterior templates, and these
before the neighbourhood and the threshold. -/
theorem visit (s : Letter.Packet.Field.Radial.System Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hK : 0 < K) (hq : 0 ≤ q) (hb : b < q)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (F : ∀ i, κ → Test i)
    (hf : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      Tendsto (fun n => law ν S (probeUnit ν S p) (a (r n))) atTop (𝓝 Q) →
      ∀ᶠ n in atTop, ∑ j, prediction (F (r n) j).val (r n) ≤ A) :
    ∀ᶠ B : ℕ in atTop, ∀ (G : ℕ → κ → Outer) (g : space Q Δ →L[ℝ] low Q Δ q)
        (T : low Q Δ q →L[ℝ] low Q Δ q),
      ‖T - 1‖ ≤ 1/4 → ‖g‖ ≤ 2 →
      (B:ℝ)^q * ‖g - (low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 →
      (∀ r : ℕ → ℕ, Tendsto r atTop atTop →
        Tendsto (fun n => law ν S (probeUnit ν S p) (a (r n))) atTop (𝓝 Q) →
        Tendsto (fun n => channel e ν (F (r n)) (G (r n))) atTop (𝓝 T) ∧
          Relay ν e r (G ∘ r) g K C D) →
      ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (a i) ∈ U →
        Effective e ν A C b B i (F i) (G i) := by
  filter_upwards [contract (κ := κ) s hν hK hq hb hC hD hA] with B hB G g T hT hg hd h
  let Y := fun i => law ν S (probeUnit ν S p) (a i)
  have := probe_visit_countablyGenerated hν hS hp ha Q

  have he : ∀ᶠ i in atTop ⊓ comap Y (𝓝 Q), Effective e ν A C b B i (F i) (G i) := by
    refine eventually_iff_seq_eventually.mpr fun r hr => ?_
    obtain ⟨ht,hl⟩ := (tendsto_probe_visit_iff hν hS hp ha).mp hr
    have hF := hf r ht hl.1
    obtain ⟨hm,hR⟩ := h r ht hl.1
    have hu : ∀ᶠ n in atTop, IsUnit (channel e ν (F (r n)) (G (r n))) ∧
        ‖(channel e ν (F (r n)) (G (r n)))⁻¹ʳ‖ ≤ 2 := by
      have h₀ : T ∈ Metric.ball (1 : low Q Δ q →L[ℝ] low Q Δ q) (1/2) := by
        rw [Metric.mem_ball,dist_eq_norm_sub T 1]
        exact hT.trans_lt (by norm_num)
      filter_upwards [hm.eventually_mem (Metric.isOpen_ball.mem_nhds h₀)] with n hn
      rw [Metric.mem_ball,dist_eq_norm_sub (channel e ν (F (r n)) (G (r n))) 1] at hn
      exact invert hn.le
    have hs := hB e r (fun n => F (r n)) (G ∘ r) g ht hF hu hg hd hR
    filter_upwards [hF,hu,hR.bounded ht hg,hs] with n hc hi hr' hs'
    exact ⟨hc,hi.1,hi.2,hr',hs'⟩
  obtain ⟨I,hI,_,⟨U,hU,hj⟩,hh⟩ := mem_inf_iff_superset.mp he
  exact ⟨U,hU,Eventually.mono hI fun i hi hu => hh ⟨hi,hj hu⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
