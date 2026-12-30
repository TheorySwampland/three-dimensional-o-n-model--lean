module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Observation

/-! Descend the ordinary moments to a functional on the commutative
algebra of open words. Coincident points have value zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word

variable {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
    (W : Fin 2 → Label s) (χ : ℝ → QuotientRing (Fin r) a.drift M) (c : J)

def pins (w : Family) : Multiset Leg := univ.val.map fun i => (w.2 i).pin

private theorem order {n : ℕ} (x y : Fin n → Leg)
    (h : univ.val.map x = univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, x i = y (σ i) := by
  have hc (t : Leg) : Fintype.card {i // x i = t} = Fintype.card {i // y i = t} := by
    have hh := congrArg (Multiset.count t) h
    rw [Multiset.count_map,Multiset.count_map,← Finset.filter_val,← Finset.filter_val] at hh
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [eq_comm (a := t),card_def] using hh
  let e (t : Leg) := Fintype.equivOfCardEq (hc t)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

private theorem center (x : Item) : x.center = x.pin.1 := by cases x <;> rfl
private theorem first (x : Item) : x.first = x.pin.2.1.val := by cases x <;> rfl

def value (w : Family) : J :=
  if Function.Injective (locations w) then c^w.1 * φ (moment a M W χ w) else 0

theorem pins_size (w : Family) : (pins w).card = w.1 := by
  rw [pins,Multiset.card_map,← card_def,card_univ,Fintype.card_fin]

theorem pinned : (value a M φ W χ c).FactorsThrough pins := by
  rintro ⟨n,u⟩ ⟨l,w⟩ h
  have he : n = l := (pins_size ⟨n,u⟩).symm.trans ((congrArg Multiset.card h).trans (pins_size ⟨l,w⟩))
  subst l
  obtain ⟨σ,hσ⟩ := order (fun i => (u i).pin) (fun i => (w i).pin) h
  have hx : locations ⟨n,u⟩ = locations ⟨n,w⟩ ∘ σ := by
    funext i
    exact (center _).trans ((congrArg Prod.fst (hσ i)).trans (center _).symm)
  have ht : tags W ⟨n,u⟩ = tags W ⟨n,w⟩ ∘ σ := by
    funext i
    exact congrArg (fun z : Leg => W z.2.2) (hσ i)
  have hu : units χ ⟨n,u⟩ = units χ ⟨n,w⟩ := by
    refine Fintype.prod_equiv σ _ _ (fun i => ?_)
    exact congrArg χ ((first _).trans ((congrArg (fun z : Leg => z.2.1.val) (hσ i)).trans (first _).symm))
  have hi : Function.Injective (locations ⟨n,w⟩ ∘ σ) ↔ Function.Injective (locations ⟨n,w⟩) :=
    ⟨fun h i j he => σ.symm.injective (h (by simp only [Function.comp_apply,Equiv.apply_symm_apply,he])),fun h => h.comp σ.injective⟩
  rw [value,value,moment,moment,hu,hx,ht,kernel_reindex]
  simp only [hi]

def functional : Space J →ₗ[J] J :=
  Cut.Free.functional (Function.extend pins (value a M φ W χ c) 0)

theorem functional_word (w : Family) :
    Network.Flow.Mark.moment (functional a M φ W χ c) w = value a M φ W χ c w := by
  rw [Network.Flow.Mark.moment,Network.Flow.Mark.word,functional,Cut.Free.functional_finset]
  exact (pinned a M φ W χ c).extend_apply _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
