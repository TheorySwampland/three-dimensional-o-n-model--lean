module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Outcome

/-! A further open neighbourhood may be chosen after fixing
the response parameters. Restriction preserves the observable,
the centred profile and the common lattice trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Peak Peak.Curvature
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable (s : Scene hν hS hp)

def narrow (V : Set (FieldLaw 2)) (ho : IsOpen V) (hv : s.F ⊆ V) : Scene hν hS hp :=
  { s with
    initial := {
      s.initial with
      O := s.initial.O ∩ V
      open_set := s.initial.open_set.inter ho
      contains := subset_inter s.initial.contains hv
      A := {
        s.initial.A with
        estimate := fun L R hL hO =>
          s.initial.A.estimate L R hL fun t ht => (hO t ht).1
        pointwise := fun t L R P hP hL hO =>
          s.initial.A.pointwise t L R P hP hL (hO.mono fun _ h x hx => (h x hx).1) } } }

variable {V : Set (FieldLaw 2)} {ho : IsOpen V} {hv : s.F ⊆ V}

theorem narrow_subset : (s.narrow V ho hv).O ⊆ s.O :=
  fun _ h => ⟨h.1.1,h.2⟩

theorem narrow_valid {z : Sample} (hz : (s.narrow V ho hv).Valid z) :
    s.Valid z ∧ (∀ t ∈ Icc z.L z.R, series ν S p t ∈ V) :=
  ⟨⟨hz.1,hz.2.1,fun t ht => ⟨(hz.2.2 t ht).1.1,(hz.2.2 t ht).2⟩⟩,
    fun t ht => (hz.2.2 t ht).1.2⟩

def LocalTests : Prop :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∀ r : Rates, s.Room r δ C₀ →
    ∃ V : Set (FieldLaw 2), IsOpen V ∧ s.F ⊆ V ∧
    ∀ (U : Set (FieldLaw 2)) (hU : IsOpen U) (hF : s.F ⊆ U), U ⊆ V →
      let q := s.narrow U hU hF
      ∀ {E : q.Correction}, E.β = s.initial.A.β →
        ∀ {w : Cutoff} {γ : ℝ} (G : Identity E w γ), G.diff = s.diff r → q.Test G

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
