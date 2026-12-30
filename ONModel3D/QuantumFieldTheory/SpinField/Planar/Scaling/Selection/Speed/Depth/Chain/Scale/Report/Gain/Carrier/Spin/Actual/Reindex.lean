module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Track

/-! Reindex a tracked observable and its exterior test on the same
realization. The lattice shift and the magnetic map act in opposite
directions on the test and on the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter MeasureTheory Critical Stress.Fixed NonGaussian
open Equator.Rigid (normalizedLaw axialUnit)
open Recovery.Plane (Realization)
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Magnetic (info)
open Selection.Network.Eliminate (sampleMesh)
open Selection.Network.Eliminate.Origin (Reading)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (remote remote_mem)
open Selection.Letter.Packet.Field.Plane.Projection (pull pull_read undo)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {S : LatticeFamily} {s : Radial.System Q Δ} {R : Spacing} {i j : ℕ → ℕ}
    {X : ℕ → Ω → ℝ} {z z' : space Q Δ}

/-- The measured map and its inverse on the magnetic field transform
the coupling and the exterior reading, respectively. -/
theorem Tracks.reindex (h : Tracks hν S s R i X z) (hj : Joint Q)
    {f g : ℕ → Ω → Ω} (hf : ∀ n, MeasurePreserving (f n) ν.toMeasure ν.toMeasure)
    (hg : ∀ n, Measurable (g n)) (hfg : ∀ n, Function.LeftInverse (g n) (f n))
    (hs : ∀ n, ∀ U : Ω → ℝ, DependsOn U (box (2*j n) : Set Site)ᶜ →
      DependsOn (U ∘ g n) (box (2*i n) : Set Site)ᶜ)
    {T U : Field 2 → Field 2}
    (hT : MeasurePreserving T (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure)
    (hU : MeasurePreserving U (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure)
    (htu : Function.LeftInverse U T)
    (he : @Measurable (Field 2) (Field 2) (info (remote 0 R)) (info (remote 0 R)) U)
    (hq : ∀ {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
      {π : ℕ → Ξ → Ω} {G : Ξ → Field 2},
      Realization ρ ν.toMeasure (normalizedLaw Q) π G (fun n => field S (axialUnit hν) (sampleMesh R (j n))) →
      Realization ρ ν.toMeasure (normalizedLaw Q) (fun n => f n ∘ π n) (T ∘ G)
        (fun n => field S (axialUnit hν) (sampleMesh R (i n))))
    (hmem : pull hT (chart s hj 0 R z) ∈ Radial.interior Q 0 R)
    (hstate : Radial.inward s 0 R ⟨_,hmem⟩ = z') :
    Tracks hν S s R j (fun n => X n ∘ f n) z' := by
  refine ⟨fun n => ⟨(h.bounded n).1.comp (hf n).measurable,(h.bounded n).2.choose,
    fun σ => (h.bounded n).2.choose_spec _⟩,?_⟩
  intro Ξ _ ρ _ π G q Y hY
  let Z : Reading ρ (normalizedLaw Q) (fun n => f n ∘ π n) (T ∘ G) (fun n => 2*i n) := {
    value n := Y.value n ∘ g n
    bounded n := ⟨(Y.bounded n).1.comp (hg n),(Y.bounded n).2.choose,
      fun _ => (Y.bounded n).2.choose_spec _⟩
    bound := ⟨Y.bound.choose,fun n _ => Y.bound.choose_spec n _⟩
    outside := Y.outside.mono fun n hn => hs n _ hn
    magnetic := pull hU Y.magnetic
    strong := by
      have ha : (⇑(pull hU Y.magnetic) ∘ T ∘ G) =ᵐ[ρ] (⇑Y.magnetic ∘ G) := by
        refine ((hT.comp q.field).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving Y.magnetic hU)).trans ?_
        exact .of_forall fun ξ => congrArg Y.magnetic (htu (G ξ))
      have hb (n : ℕ) : (Y.value n ∘ g n) ∘ (f n ∘ π n) = Y.value n ∘ π n :=
        funext fun ξ => congrArg (Y.value n) (hfg n (π n ξ))
      refine ⟨(memLp_congr_ae ha).mpr Y.strong.fixed,fun n => by rw [hb]; exact Y.strong.varying n,
        Y.strong.limit.congr fun n => ?_⟩
      rw [hb]
      exact integral_congr_ae (ha.mono fun ξ hξ => congrArg (fun a : ℝ => ((Y.value n ∘ π n) ξ-a)^2) hξ.symm) }
  have hZ : Z.magnetic ∈ Radial.exterior s 0 R :=
    (remote_mem s ..).mpr (pull_read hU he ((remote_mem s ..).mp hY))
  have hp : ⟪z,Radial.outward s 0 R ⟨_,hZ⟩⟫ = ⟪z',Radial.outward s 0 R ⟨_,hY⟩⟫ := by
    rw [← chart_outer s 0 R hj,← hstate,← Radial.pairing]
    change ⟪chart s hj 0 R z,pull hU Y.magnetic⟫ = ⟪pull hT (chart s hj 0 R z),Y.magnetic⟫
    rw [← (pull hT).inner_map_map,undo hT hU htu]
  rw [← hp]
  refine (h.limit (hq q) Z hZ).congr fun n => ?_
  have hm := (h.bounded n).1.mul ((Y.bounded n).1.comp (hg n))
  have hi := integral_map (hf n).measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := ν.toMeasure.map (f n)))
  rw [(hf n).map_eq] at hi
  refine hi.trans (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [Pi.mul_apply,Function.comp_apply,hfg n σ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
