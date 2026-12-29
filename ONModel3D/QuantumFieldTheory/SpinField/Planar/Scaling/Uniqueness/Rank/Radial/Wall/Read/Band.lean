module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Band

/-! Choose the preimage at twice the logarithmic depth and flow it
forward halfway. The resulting representatives lie in the range of
their own dilation. Symmetry gives both consistency and the original
norm bound without any assumption of a discrete energy spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Stress.Insertion.Radial (UnitRadius flow_symm flow_mul flow_one Band unit_one)

variable {G : ScalarStressKernel 2 (Fin 2)} {ρ K : ℝ}

theorem band_of_inverse (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {x : Space G Δ}
    (h : ∀ t : ℝ, UnitRadius t → ∃ y : Space G Δ,
      ‖y‖ ≤ K * t^(-ρ) ∧ flow G Δ t y = x) :
    x ∈ Band G Δ ρ := by
  classical
  have he (t : ℝ) : ∃ y : Space G Δ, UnitRadius t →
      ‖y‖ ≤ K * t^(-ρ) ∧ flow G Δ t y = x := by
    by_cases ht : UnitRadius t
    · obtain ⟨y,hy⟩ := h t ht
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun ha => (ht ha).elim⟩
  choose y hy using he
  let z (t : ℝ) := flow G Δ t (y (t*t))
  have hr (t : ℝ) (ht : UnitRadius t) : flow G Δ t (z t) = x := by
    dsimp only [z]
    rw [flow_mul hc hb ht ht,(hy _ (ht.mul ht)).2]
  refine ⟨z,⟨?_,K,?_⟩,by simpa only [flow_one hc hb] using hr 1 unit_one⟩
  · intro s t hs ht
    let d := flow G Δ s (z (s*t)) - z t
    have hd : flow G Δ t d = 0 := by
      dsimp only [d]
      rw [map_sub,flow_mul hc hb ht hs,mul_comm t s,
        hr _ (hs.mul ht),hr _ ht,sub_self]
    have hd' : d = flow G Δ t (flow G Δ s (flow G Δ s (y ((s*t)*(s*t)))) - y (t*t)) := by
      have comm (w : Space G Δ) : flow G Δ s (flow G Δ t w) = flow G Δ t (flow G Δ s w) := by
        rw [flow_mul hc hb hs ht,flow_mul hc hb ht hs,mul_comm]
      dsimp only [d,z]
      rw [map_sub,← flow_mul hc hb hs ht,comm (y _),comm]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪d,d⟫_ℝ = 0
    calc
      _ = ⟪d,flow G Δ t (flow G Δ s (flow G Δ s (y ((s*t)*(s*t)))) - y (t*t))⟫_ℝ :=
        congrArg (fun w => ⟪d,w⟫_ℝ) hd'
      _ = 0 := by rw [← flow_symm hc hb ht,hd,inner_zero_left]
  intro t ht
  refine le_trans ?_ (hy t ht).1
  by_cases hn : z t = 0
  · rw [hn,norm_zero]
    exact norm_nonneg _
  refine (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hn)).mp ?_
  calc
    ‖z t‖ * ‖z t‖ = ⟪z t,z t⟫_ℝ := by rw [real_inner_self_eq_norm_sq,sq]
    _ = ⟪z t,y t⟫_ℝ := by
      rw [show z t = flow G Δ t (y (t*t)) from rfl,flow_symm hc hb ht,
        flow_symm hc hb ht (y (t*t)) (y t),(hy t ht).2,flow_mul hc hb ht ht,
        (hy _ (ht.mul ht)).2]
    _ ≤ _ := real_inner_le_norm _ _

variable {v : Magnetic Q} {V : space Q Δ} {hm : Collision.HasProducts (normalizedLaw Q)}

theorem Represents.band (h : Represents Q Δ v V hm)
    (hw : WardMoments (normalizedLaw Q))
    (hk : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hg : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hb : Dual.Bounded Q Δ ρ K v) (hK : 0 ≤ K) :
    V ∈ Band (magneticExtension (normalizedKernel Q)) Δ ρ := by
  refine band_of_inverse (K := K / (8:ℝ)^(-ρ)) hg.conformal hg.bounded fun t ht => ?_
  obtain ⟨y,hy,he⟩ := h.inverse hw hk hg hb hK (s := ⟨t,ht.1⟩) ht.2
  refine ⟨y,hy.trans_eq ?_,he⟩
  change K * (t / 8)^(-ρ) = _
  rw [Real.div_rpow ht.1.le (by norm_num)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
