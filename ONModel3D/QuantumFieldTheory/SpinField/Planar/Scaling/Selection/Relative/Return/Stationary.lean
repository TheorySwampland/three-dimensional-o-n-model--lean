module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Experiment

/-! The actual detected experiment places the stationary potential,
its low projections, and the reverse law on one finite algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Critical NonGaussian Reference Reference.Action Reference.Action.Series MvPowerSeries Module
open Meet.Restart.Layer (unitTest)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}
    {K : Channel c A} {b : Basis ι ℝ E} {P : Pattern A → MvPowerSeries ι ℝ}
    {q : Letters A} {G : ι → MvPowerSeries ι ℝ}

structure StationaryCoordinates (K : Channel c A) (b : Basis ι ℝ E)
    (P : Pattern A → MvPowerSeries ι ℝ) (q : Letters A) (G : ι → MvPowerSeries ι ℝ) where
  detector : Detector A E
  offset : ι → ℝ
  inverse : ι → MvPowerSeries ι ℝ
  centered : ∀ i, constantCoeff (inverse i) = 0
  tangent : ∀ i j, coeff (Finsupp.single j 1) (inverse i) = if i = j then 1 else 0
  left : ∀ i, subst inverse (column b detector _ P i - C (offset i)) = X i
  right : ∀ i, subst (fun j => column b detector _ P j - C (offset j)) (inverse i) = X i
  experiment : Experiment K b detector (subst inverse ∘ P) q
  detected : ∀ i, column b detector _ (subst inverse ∘ P) i = C (offset i) + X i
  conjugacy : ∀ i, subst (step (force K b detector (subst inverse ∘ P))) (inverse i) =
    subst inverse (step G i)

namespace StationaryCoordinates

variable (s : StationaryCoordinates K b P q G)

abbrev drift : ι → MvPowerSeries ι ℝ := force K b s.detector (subst s.inverse ∘ P)

def eval (M : ℕ) : MvPowerSeries ι ℝ →ₐ[ℝ] QuotientRing ι s.drift M :=
  atRoot s.drift M s.inverse s.centered

theorem potential_position (M : ℕ) (i : ι) :
    s.eval M (step G i) = read s.drift M (s.inverse i) := by
  rw [eval,atRoot_apply,root_position_fixed s.experiment.zero s.conjugacy]

theorem word_stationary (M : ℕ) :
    update K _ (s.eval M ∘ P) = s.eval M ∘ P := by
  have he : s.eval M ∘ P = read s.drift M ∘ subst s.inverse ∘ P :=
    funext fun p => atRoot_apply s.centered M (P p)
  rw [he]
  exact s.experiment.carries.fixed s.experiment.zero M

theorem linearization (M : ℕ) :
    derivative s.drift M s.inverse * (1 + derivative s.drift M s.drift) =
      jacobian s.drift M (step G) s.inverse * derivative s.drift M s.inverse :=
  coordinate_linearization s.experiment.zero s.centered s.conjugacy M

end StationaryCoordinates

omit [DecidableEq ι] in
private theorem subst_constant {f : ι → MvPowerSeries ι ℝ}
    (hf : ∀ i, constantCoeff (f i) = 0) (p : MvPowerSeries ι ℝ)
    : constantCoeff (subst f p) = constantCoeff p := by
  have he := hasSubst_of_constantCoeff_zero hf
  have h := constantCoeff_subst_eq_zero he hf (show constantCoeff (p - C (constantCoeff p)) = 0 by
    rw [map_sub,constantCoeff_C,sub_self])
  rwa [subst_sub he,subst_C,map_sub,constantCoeff_C,sub_eq_zero] at h

section Packet

open Letter.Packet.Field

variable [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r) {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem packet_coordinates
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v) :
    Nonempty (StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) := by
  obtain ⟨D,t,f,hf,ht,hl,hr,⟨hex⟩,hdet,_,hstep⟩ := s.experiment hν hS hp hQ he
  have hφ (i : Fin r) :
      constantCoeff (column s.orthonormalBasis.toBasis D _
        (Center.Test.words v.estimates s.dynamics.Q) i - C (t i)) = 0 := by
    have h := congrArg constantCoeff (hl i)
    rwa [subst_constant hf,constantCoeff_X] at h
  exact ⟨⟨D,t,f,hf,ht,hl,hr,hex,hdet,coordinate_conjugacy s.dynamics.graph.zero hf hφ hr hstep⟩⟩

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

theorem packet_potential (M : ℕ) (L : LocalTest.regular v.fixed →ₗ[ℝ] ℝ) :
    a.eval M (evaluate L s.dynamics.potential) =
      a.eval M (evaluate L (linear (E := ↥(v.U.Sym v.fixed)) (v.U.I v.fixed)
        (linear (F := ↥(v.U.Sym v.fixed)) (v.U.C v.estimates)
          (LocalTest.rootCoordinate v.homogeneous s.dynamics.T s.dynamics.potential)))) := by
  rw [← s.dynamics.forward]
  exact (atRoot_change a.experiment.zero s.dynamics.graph.zero a.centered a.conjugacy
    M L s.dynamics.potential).symm

theorem packet_posterior (M : ℕ) :
    a.eval M (Center.reading s.dynamics.Q (embed (unitTest v.estimates))) = 1 ∧
      ∀ u : LocalTest.regular v.fixed,
        a.eval M (Center.reading s.dynamics.Q (embed u)) =
          a.eval M (Center.reading s.dynamics.Q
            (backward s.dynamics.b (s.dynamics.T s.dynamics.potential) (embed u))) :=
  atRoot_law a.experiment.zero s.dynamics.graph.zero a.centered a.conjugacy
    s.dynamics.center s.dynamics.right s.dynamics.law M

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
