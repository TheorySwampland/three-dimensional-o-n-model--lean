module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Turn

/-! The payoffs and microscopic sensors determine the symmetry of every
observed input cylinder, even for arbitrary corrected rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian


open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Carrier.Spin (turn carryWord)
open LayerBridge.Exterior (read)

namespace Turn

structure Matches (a : Turn L B) (g : Group3) (r : Rows L B) (p : Prices L B) : Prop where
  weight : ∀ z y, p.factor (a.target z) (a.move z y) = p.factor z y
  sensor : ∀ z d σ y,
    (r.sensor (a.target z) (a.localMap z d) (read L.region (turn g⁻¹ σ))).mass (a.color z d y) =
    (r.sensor z d (read L.region σ)).mass y

def Central (a : Turn L B) (β : Group3 →* Equiv.Perm B) (g : Group3)
    (S : Finset Site) : Prop :=
  ∀ z ∈ S, ∃ u : ↥L.leaf, u.val = site g.1 z ∧ (a.target u).val = z ∧
    a.localMap u = (digit g.1 m).symm ∧ ∀ d, a.color u d = (β g).symm

variable {a : Turn L B} {r : Rows L B} {p : Prices L B} {g : Group3}
    {β : Group3 →* Equiv.Perm B} {S : Finset Site}
    (t : Balance.Track B ρ J b G)

omit [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] [Nonempty U] [Fintype U] [Fintype B] in
theorem Central.input (h : a.Central β g S) (x : L.State B U) (z : Site) (hz : z ∈ S) :
    L.input x (site g.1 z) = carryWord β g m (L.input (a.perm x) z) := by
  obtain ⟨u,hu,hz',hd,hc⟩ := h z hz
  rw [← hu,← hz',a.input]
  funext i
  change _ = β g (a.move u _ ((digit g.1 m).symm i))
  simp only [move,hd,Equiv.symm_symm,Equiv.apply_symm_apply,hc]

theorem Matches.permutes (h : a.Matches g r p) (σ : SpinConfiguration 2) :
    Growth.Permutes (r.book t) 1 (read L.region σ) (read L.region (turn g⁻¹ σ))
      a.perm a.index := by
  have hl : ∀ j, L.level (a.index j) = L.level j := fun j => by cases j <;> rfl
  have he : ∀ j (x y : L.State B U),
      a.perm x (a.index j) = a.perm y (a.index j) ↔ x j = y j := by
    rintro (j|j) x y
    · change a.perm x (.inl (a.pairs j)) = a.perm y (.inl (a.pairs j)) ↔ _
      rw [a.perm_entry,a.perm_entry,(a.color j.1 j.2).injective.eq_iff]
    rfl
  refine ⟨?_,hl,he,?_⟩
  · intro x y hxy j hj
    obtain ⟨u,rfl⟩ := a.index.surjective j
    exact (he u x y).mpr (hxy u ((hl u).symm.trans_lt hj))
  rintro (⟨z,d⟩|j) hj x
  · change (r.sensor (a.target z) (a.localMap z d) _).mass
      (a.perm x (.inl (a.pairs (z,d)))) = _
    rw [a.perm_entry]
    exact h.sensor z d σ _
  exact False.elim (Nat.not_lt_of_le (Nat.succ_pos j.val.1) hj)

theorem Matches.acts {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)
    (h : a.Matches g r p) (hc : a.Central β g S) :
    Volume.Acts β (r.volume t p hν) g S := by
  refine ⟨a.perm,a.index,h.permutes t,?_,hc.input⟩
  intro σ x
  change p.value (L.input x) = p.value (L.input (a.perm x))
  refine Fintype.prod_equiv a.target _ _ fun z => ?_
  exact (h.weight z _).symm.trans (congrArg _ (a.input x z).symm)

end Turn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
