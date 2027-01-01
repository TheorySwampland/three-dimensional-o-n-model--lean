module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Pullback

/-! Read a private tree on any support containing its active leaves. This permits pointwise multiplication before passing to graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous


variable {Θ : Type} [Fintype Θ] {c l : ℝ}
    {f : Report.Fourier m A Θ Δ c} {mark : Fin 2 → A → ℝ} {D X : Finset Site}

theorem descend (hf : f.Realizes v.K mark l) (x : Test) (d : ℕ) (t : Letter.Pattern A)
    (h : forest m l d t.1 ⊆ X) :
    observe a M t (((Selection.Return.Local.posterior s)^d) x) =
      ∑ y : ↥X → A, a.eval M (C (likelihood v.K l d (extend y) t)) * observe a M ⟨X,y⟩ x := by
  induction d generalizing t with
  | zero =>
    have ht : t.1 ⊆ X := fun i hi => h (mem_forest (D := t.1) ⟨i,hi⟩ (Fin.elim0 : Leaf m l 0))
    rw [pow_zero]
    refine (refine_observe a M t ht x).trans (sum_congr rfl fun y _ => ?_)
    rw [likelihood_initial _ t ht]
    split <;> simp
  | succ d ih =>
    rw [pow_succ',mul_apply_eq_comp,active_pull a M hf t (covers_next m l t.1)]
    have hu (a' : ↥(children m l t.1) → A) := ih ⟨children m l t.1,a'⟩ (down h)
    simp only [hu,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [likelihood_step,map_sum,map_sum,sum_mul]
    exact sum_congr rfl fun z _ => by rw [map_mul,map_mul,mul_assoc]

theorem on_fine (hf : f.Realizes v.K mark l) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : B →ₐ[ℝ] J) {q : Letter.Pattern A → J}
    (hl : ∀ t, φ (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = q t)
    {x : Test} {g : (↥D → A) → R} (hx : Written x g)
    (i : Site) (d : ℕ) (t : Letter.Pattern A) (h : forest m l d t.1 ⊆ X)
    (hD : StatisticalMechanics.move i D ⊆ X) :
    φ (observe a M t (fine s i d x)) =
      ∑ y : ↥X → A, likelihood v.K l d (extend y) t •
        (φ (a.eval M (g (Meet.Reading.project hD y ∘ StatisticalMechanics.moveIndex i D))) *
        q ⟨X,y⟩) := by
  rw [fine,descend a M hf _ _ _ h,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul,c_eq_algebraMap,AlgHom.commutes,AlgHom.commutes,← Algebra.smul_def]
  have hh := sampled a M φ hl ((hx.shift i).larger hD) ⟨X,y⟩ (Subset.refl _)
  simp only [sumOn,show ∀ z : ↥X → A, Meet.Reading.project (Subset.refl X) z = z from
    fun _ => rfl,Finset.sum_filter,sum_ite_eq',mem_univ,ite_true] at hh
  rw [hh]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
