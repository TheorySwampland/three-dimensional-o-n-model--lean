module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Result

/-! Choose the wall ratio before the unit multiplier. At a good
ratio every sufficiently small perturbation of the two templates works
on a common neighborhood of the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Network.Eliminate.Origin (Middle)
open Network.Eliminate.Sample (Exterior)
open Letter.Packet.Field.Radial (System)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R : Spacing} {Δ C D q d b : ℝ}

def input (hν : IsFreeBoundaryState betaChi ν) {κ : Type} {u v : ℝ} (R : Spacing)
    (c : κ → Label u v →₀ ℝ) (i : ℕ) (z : Spacing) (j : κ) : Test i :=
  Eliminate.Sample.inner hν (sampleMesh R i) i (weighted z (c j))

def output (hν : IsFreeBoundaryState betaChi ν) {κ : Type} (R : Spacing) (Δ : ℝ)
    (Y : κ → Exterior →₀ ℝ) (i : ℕ) (z : Spacing) (j : κ) : Outer :=
  Eliminate.Sample.outer hν (sampleMesh R i) Δ (weighted z (Y j))

def neighborhood (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (R : Spacing) : Filter ℕ :=
  atTop ⊓ comap (fun i => law ν S (probeUnit ν S p) (sampleMesh R i)) (𝓝 Q)

def Suitable (hν : IsFreeBoundaryState betaChi ν) {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] (e : OrthonormalBasis κ ℝ (low Q Δ d))
    {u v : ℝ} (c : κ → Label u v →₀ ℝ) (R : Spacing) (A C b : ℝ) (B : ℕ)
    (Y : κ → Exterior →₀ ℝ) (i : ℕ) (z : Spacing) : Prop :=
  let f := realize e c Q Δ
  let g := (realize e Y Q Δ).adjoint
  ‖g.comp f - 1‖ ≤ 1/4 → ‖g‖ ≤ 2 →
    (B:ℝ)^d * ‖g - (low Q Δ d).orthogonalProjectionOnto‖ ≤ 1 →
    Height.Effective e ν A C b B i (input hν R c i z) (output hν R Δ Y i z)

theorem valid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 ≤ q) (hb : b < q) (hd : q ≤ d)
    (hm : Middle ν S p Q R C) (hh : Height.Hidden hν S p Q R (2/R.val) q D)
    {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ d)]
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) {u v : ℝ} (hv : v < R.val)
    (c : κ → Label u v →₀ ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : κ → Exterior →₀ ℝ,
      ∀ᶠ x in neighborhood ν S p Q R ×ˢ 𝓝 (⟨1,one_pos⟩ : Spacing),
        Suitable hν e c R A C b B Y x.1 x.2 := by
  obtain ⟨A,hA,hprice⟩ := price hν hS hp hQ R.property hv c
  have hK : 0 < 2/R.val := div_pos two_pos R.property
  have ha := Eliminate.vanishing R
  have : IsCountablyGenerated (neighborhood ν S p Q R) :=
    probe_visit_countablyGenerated hν hS hp ha Q
  refine ⟨A,hA,uniform (l := neighborhood ν S p Q R) (c := (⟨1,one_pos⟩ : Spacing))
    (P := Suitable hν e c R A C b) inf_le_left ?_⟩
  intro z hz
  have hz' : Tendsto (fun i => (z i).val) atTop (𝓝 1) := tendsto_subtype_rng.mp hz
  filter_upwards [Wall.visit e s hν hS hp ha hK hq hb hd hC hD hA
    (fun i => input hν R c i (z i)) (fun r hr hl => hprice (z := z ∘ r)
      (ha.comp hr) hl ((Eliminate.radius_limit R).comp hr) (hz'.comp hr))] with B hB Y
  let f := realize e c Q Δ
  let g := (realize e Y Q Δ).adjoint
  by_cases hc : ‖g.comp f - 1‖ ≤ 1/4 ∧ ‖g‖ ≤ 2 ∧
      (B:ℝ)^d * ‖g - (low Q Δ d).orthogonalProjectionOnto‖ ≤ 1
  · obtain ⟨U,hU,he⟩ := hB (fun i => output hν R Δ Y i (z i)) g (g.comp f)
      hc.1 hc.2.1 hc.2.2 fun r hr hl =>
        ⟨operator (z := z ∘ r) hν hS hp (ha.comp hr) hl s ((Eliminate.radius_limit R).comp hr)
          hv (hz'.comp hr) e c Y,
         joint (z := z ∘ r) (a := sampleMesh R ∘ r) hν (fun V => Wall.relay hν hS hp hQ s hR hC hm hh e V hr hl) (hz'.comp hr) Y⟩
    have hu : ∀ᶠ i in neighborhood ν S p Q R,
        law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U :=
      mem_inf_of_right (mem_comap.mpr ⟨U,hU,Set.Subset.rfl⟩)
    filter_upwards [he.filter_mono (show neighborhood ν S p Q R ≤ atTop from inf_le_left),hu]
      with i hi hu
    exact fun _ _ _ => hi hu
  exact Eventually.of_forall fun i h₁ h₂ h₃ => (hc ⟨h₁,h₂,h₃⟩).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
