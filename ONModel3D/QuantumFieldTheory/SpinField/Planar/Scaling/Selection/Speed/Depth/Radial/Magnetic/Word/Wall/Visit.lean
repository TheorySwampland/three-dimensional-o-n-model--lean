module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Visit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! One ratio and neighbourhood work for all wall inputs. Erase
all rows through the larger magnetic cutoff, then estimate the remaining
prediction with the smaller power available in the full physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Eliminate (low step)
open Network.Eliminate.Wall (Test Outer row channel erase erase_price erase_pair)
open scoped Topology Ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ A C D K d q b : ℝ} {a : ℕ → Spacing}
    {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ d)]

theorem visit (e : OrthonormalBasis κ ℝ (low Q Δ d)) (s : Letter.Packet.Field.Radial.System Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hK : 0 < K) (hq : 0 ≤ q) (hb : b < q) (hd : q ≤ d)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (F : ∀ i, κ → Test i)
    (hf : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      Tendsto (fun n => law ν S (probeUnit ν S p) (a (r n))) atTop (𝓝 Q) →
      ∀ᶠ n in atTop, ∑ j, prediction (F (r n) j).val (r n) ≤ A) :
    ∀ᶠ B : ℕ in atTop, ∀ (G : ℕ → κ → Outer) (g : space Q Δ →L[ℝ] low Q Δ d)
        (T : low Q Δ d →L[ℝ] low Q Δ d),
      ‖T - 1‖ ≤ 1/4 → ‖g‖ ≤ 2 →
      (B:ℝ)^d * ‖g - (low Q Δ d).orthogonalProjectionOnto‖ ≤ 1 →
      (∀ r : ℕ → ℕ, Tendsto r atTop atTop →
        Tendsto (fun n => law ν S (probeUnit ν S p) (a (r n))) atTop (𝓝 Q) →
        Tendsto (fun n => channel e ν (F (r n)) (G (r n))) atTop (𝓝 T) ∧
          Joint ν e r (G ∘ r) g K C D q) →
      ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (a i) ∈ U →
        Height.Effective e ν A C b B i (F i) (G i) := by
  let : FiniteDimensional ℝ (low Q Δ q) := s.finite q
  let M := 1 + (2*(2*C+1))*A
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [Height.transfer (Q := Q) (Δ := Δ) hν hK hq hb (mul_nonneg hC hM.le)
    (mul_nonneg hD hM.le) M,eventually_ge_atTop 1] with B hB hB₀ G g T hT hg hδ h
  have hred := reduced_scale hd (Nat.one_le_cast.mpr hB₀) hδ
  let Y := fun i => law ν S (probeUnit ν S p) (a i)
  have := probe_visit_countablyGenerated hν hS hp ha Q
  have he : ∀ᶠ i in atTop ⊓ comap Y (𝓝 Q), Height.Effective e ν A C b B i (F i) (G i) := by
    refine eventually_iff_seq_eventually.mpr fun r hr => ?_
    obtain ⟨ht,hl⟩ := (tendsto_probe_visit_iff hν hS hp ha).mp hr
    have hF := hf r ht hl.1
    obtain ⟨hm,hR⟩ := h r ht hl.1
    have hrow := hR.bound ht hg
    have hu : ∀ᶠ n in atTop, IsUnit (channel e ν (F (r n)) (G (r n))) ∧
        ‖(channel e ν (F (r n)) (G (r n)))⁻¹ʳ‖ ≤ 2 := by
      have h₀ : T ∈ Metric.ball (1 : low Q Δ d →L[ℝ] low Q Δ d) (1/2) := by
        rw [Metric.mem_ball,dist_eq_norm_sub T 1]
        exact hT.trans_lt (by norm_num)
      filter_upwards [hm.eventually_mem (Metric.isOpen_ball.mem_nhds h₀)] with n hn
      rw [Metric.mem_ball,dist_eq_norm_sub (channel e ν (F (r n)) (G (r n))) 1] at hn
      exact Eliminate.invert hn.le
    choose X hx hx' using fun i =>
      Eliminate.Wall.worst (R := B*r i) (erase e ν (F (r i)) (G (r i))) ((B:ℝ)^(-b))
    let Z := fun i => erase e ν (F (r i)) (G (r i)) (X i)
    have hz : ∀ᶠ i in atTop, prediction (Z i).val (r i) ≤ M := by
      filter_upwards [hF,hu,hrow] with i hi hv hw
      exact erase_price e hi hv.2 (hx i) (hw (X i) (hx i))
    have hj : ∀ᶠ i in atTop, row e ν (r i) (G (r i)) (Z i) = 0 :=
      hu.mono fun i hi => erase_pair e ν (F (r i)) (G (r i)) hi.1 (X i)
    have hs : ∀ᶠ i in atTop, IsBoundedObservable (Z i).val ∧
        DependsOn (Z i).val (box (r i) : Set Site) ∧ prediction (Z i).val (r i) ≤ M :=
      hz.mono fun i hi => ⟨(Z i).property.1,(Z i).property.2,hi⟩
    have hstep := hB ht hs s hred (hR.reflected hM hz hj)
    filter_upwards [hF,hu,hrow,hstep] with i hc hi hr' hs'
    exact ⟨hc,hi.1,hi.2,hr',hx' i hs'⟩
  obtain ⟨I,hI,_,⟨U,hU,hj⟩,hh⟩ := mem_inf_iff_superset.mp he
  exact ⟨U,hU,Eventually.mono hI fun i hi hu => hh ⟨hi,hj hu⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
