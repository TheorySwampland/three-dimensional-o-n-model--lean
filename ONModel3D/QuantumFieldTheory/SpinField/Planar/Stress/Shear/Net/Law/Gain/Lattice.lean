module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! Mean absolute score cumulants and differences between nested
tables pass to the limit before averaging the public parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open NonGaussian Limit
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : Grid.Law} {μ : FieldLaw 2} {z : Spacing → Spacing}
    {Δ c M L : ℝ} {m : ℕ → ℕ} {S : LatticeFamily}
    {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    {k : ℕ} {n : ℕ}

private theorem location (a : Spacing) (x : Point 2)
    (hm : StrictMono m) :
    Tendsto (fun j => position (spacing a (m j)) (Collision.cell (spacing a (m j)) x))
      atTop (𝓝 x) :=
  (tendsto_rounded x).comp
    ((Ratio.tendsto_atBot_of_vanishing (spacing_vanishing a)).comp hm.tendsto_atTop)

theorem limit_far (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (hc : Limit.Unit ν z Δ c m)
    (W : Grid.Window) (H : Grid.Marks) (hk : 1 ≤ (k:ℝ)) (hl : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    (a : Spacing) (x : Point 2) (t : Grid.Net.Public H)
    (i : Fin n → Grid.Net.Index k M) (b : Fin n → Axis) :
    Tendsto (fun j => ∫ σ, |value ν (Grid.Net.table W ν H k (m j) M t) n i b σ| ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, |(Sensor.table (Limit.window W c) H k hk M Δ a x t).read μ n i b ω|
        ∂μ.toMeasure)) := by
  obtain ⟨u,_,_⟩ := Response.magnetic_detector h.normalized (by linarith [h.lower])
  obtain ⟨p,q,hp,hq,hj⟩ :=
    (recording W H k hk a t u hν hS h.convergence hc hl hM
      (location a x hc.indices)).exists_laws
  have ht := hp.far_tendsto n i b
  rw [integral_of_preserving hq (measurable_read q id n i b).abs] at ht
  simp only [read_field hq] at ht
  refine ht.congr' ?_
  filter_upwards [hj] with j hj
  have hb := spin_match hν hj
  rw [integral_of_preserving hb.preserving (measurable_read (p j) id n i b).abs]
  exact integral_congr_ae (Eventually.of_forall fun σ => congrArg abs (hb.mean_eq n i b σ))

theorem limit_near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) (hc : Limit.Unit ν z Δ c m)
    (W : Grid.Window) (H : Grid.Marks) (hk : 1 ≤ (k:ℝ)) (hl : 4 ≤ (k:ℝ)) (hL : 1 ≤ L)
    (hle : L ≤ M) (a : Spacing) (x : Point 2) (t : Grid.Net.Public H)
    (i : Fin n → Grid.Net.Index k L) (b : Fin n → Axis) :
    let e := Grid.Net.includeIndex k hle
    Tendsto (fun j => ∫ σ,
      |value ν (Grid.Net.table W ν H k (m j) M t) n (e ∘ i) b σ -
       value ν (Grid.Net.table W ν H k (m j) L t) n i b σ| ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, |(Sensor.table (Limit.window W c) H k hk M Δ a x t).read μ n (e ∘ i) b ω -
        (Sensor.table (Limit.window W c) H k hk L Δ a x t).read μ n i b ω| ∂μ.toMeasure)) := by
  obtain ⟨u,_,_⟩ := Response.magnetic_detector h.normalized (by linarith [h.lower])
  let e := Grid.Net.includeIndex k hle
  obtain ⟨p,q,hp,hq,hj⟩ :=
    (recording W H k hk a t u hν hS h.convergence hc hl (hL.trans hle)
      (location a x hc.indices)).exists_laws
  have ht := hp.near_tendsto e n i b
  have hm (ρ : ProbabilityMeasure (Data (Grid.Net.Index k M))) :
      Measurable (fun x => |read ρ id n (e ∘ i) b x - read ρ e n i b x|) :=
    ((measurable_read ρ id n (e ∘ i) b).sub (measurable_read ρ e n i b)).abs
  rw [integral_of_preserving hq (hm q)] at ht
  have he := field_trim e hq
    (Sensor.retain_signal (Limit.window W c) H k hk Δ a x hle t)
    (Sensor.retain_velocity (Limit.window W c) H k hk Δ a x hle t) n i b
  simp only [read_field hq,he] at ht
  refine ht.congr' ?_
  filter_upwards [hj,hc.indices.tendsto_atTop.eventually (eventually_ge_atTop 4)] with j hj hj'
  have hb := spin_match hν hj
  have hr := Grid.Net.trim_table W ν H hl (by exact_mod_cast hj' : 4 ≤ (m j:ℝ)) hL hle t
  rw [integral_of_preserving hb.preserving (hm (p j))]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  refine congrArg abs (congrArg₂ (· - ·) (hb.mean_eq n (e ∘ i) b σ) ?_)
  let y := Collision.cell (spacing a (m j)) x
  have hx := spin_trim hν hj hr n i b (shiftSpin (-y) σ)
  have hy : shiftSpin y (shiftSpin (-y) σ) = σ := by
    funext l
    simp only [shiftSpin,← add_assoc,neg_add_cancel,zero_add]
  simp only [show Collision.cell (spacing a (m j)) x = y by rfl,hy] at hx
  exact hx

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
