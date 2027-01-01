module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Directions

/-! Convert a single mixed estimate into all patch charges needed
for the angular integration. This does not replace a uniform lattice
estimate by a bound on each individual test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

def Cost (m : ℕ) (C K ε κ a B : ℝ) (P : Tile) (A : ℝ) :=
  ∀ v, MixedPrice m C K ε κ a B (Source.Gate.width P.s) (Profile.span P.s) P.originAt
    (Patch.mark P B) v → |v| ≤ A

def FixedEstimate (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2))
    (m : ℕ) (C K ε κ N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ {P : Tile} {B}, Patch P.double B → B = Source.Gate.scale P.t P.s P.u P.center →
      Range B (Source.Gate.width P.s) (Profile.span P.s) P.originAt (Patch.mark P B) (r.b_f*M/100) →
      ∀ A, Cost m C K ε κ (s.size z) B P A →
        Tile.FixedBound P F w B (Patch.mark P B) A

def FixedPrices (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ),
    ∃ C ≥ (1:ℝ), ∀ m : ℕ, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), FixedEstimate s r O m C K ε κ N ξ

theorem fixed_estimate {k : ℕ} {D : ℝ}
    (h : MixedEstimate s r O k m D ε κ C K N ξ)
    (hd : ∀ {P : Tile} {B}, Patch P.double B → B = Source.Gate.scale P.t P.s P.u P.center →
      ∀ x : Point 2, ‖x‖ ≤ 1 → Final.Moment.Directions k D B (P.family x)) :
    FixedEstimate s r O m C K ε κ N ξ := by
  intro z hz ho hn hξ M F w P B e hs hr A ha i g hg J hJ x hx j hj V hV
  let f (v : Point 2) := Final.Moment.readWeighted F w
    (Source.Motion.lengthLog P.t P.s (P.source v) P.u) g J i
  have he : (fun v => Final.Moment.readWeighted F w (P.family x v) g J i) =
      fun v => f (x+v) := rfl
  have hh := h z hz ho hn hξ _ _ _ _ _ hr _ g (Tile.family_smooth (Tile.single e).curve x)
    (fun _ hv => Tile.family_shape e hs hx hv) (hd e hs x hx) hg J hJ i j hj V hV
  change MixedPrice _ _ _ _ _ _ _ _ _ _ _
    (iteratedFDeriv ℝ j (fun v => Final.Moment.readWeighted F w (P.family x v) g J i) 0 V) at hh
  rw [he,iteratedFDeriv_comp_add_left,add_zero] at hh
  exact ha _ hh

theorem fixed_prices (h : Final.Moment.Mixed s) : FixedPrices s := by
  obtain ⟨δ,hδ,C₀,h₀,ε,hε,C,hC,k,h⟩ := h
  obtain ⟨D,hD,hd⟩ := Tile.directions k
  refine ⟨δ,hδ,C₀,h₀,ε,hε,C,hC,?_⟩
  intro m
  obtain ⟨O,ho,hf,h⟩ := h D hD m
  refine ⟨O,ho,hf,?_⟩
  intro κ hκ r hr
  obtain ⟨K,hK,N,ξ,hξ,hh⟩ := h κ hκ r hr
  exact ⟨K,hK,N,ξ,hξ,fixed_estimate hh hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
