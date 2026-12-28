module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Periodic.Four

/-! Local edge and charge data for a finite graph. No assumption on the
entrance vertex or its incoming mass is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

open MeasureTheory NonGaussian Bridge
open Bridge.Prediction (region)
open Relative.Probe (frame)
open StatisticalMechanics.PhaseDiagram

/-- Every internal positive lattice bond has its own edge in the graph. -/
def Inside {I E : Type} (g : Bridge.Graph I E) (P : Site → I) (Z : Finset Site) : Prop :=
  ∃ κ : ↥(XY.Current.internalBonds Z) ↪ E, ∀ e,
    g.left (κ e) = P e.val.1 ∧ g.right (κ e) = P (StatisticalMechanics.target e.val) ∧
      betaChi ≤ g.coupling (κ e)

theorem Inside.periodic {P : StatisticalMechanics.PhaseDiagram.Threshold.Side}
    {z : StatisticalMechanics.PhaseDiagram.Threshold.Cube P} {Z : Finset Site}
    (h : Set.InjOn (Region.place z) Z) :
    Inside (Region.graph P) (Region.place z) Z := by
  let κ : ↥(XY.Current.internalBonds Z) ↪ StatisticalMechanics.Susceptibility.Torus.Edge P :=
    ⟨fun e => (Region.place z e.val.1,e.val.2), by
      intro e f he
      refine Subtype.ext (Prod.ext ?_ (Prod.mk.inj he).2)
      exact h (XY.Current.mem_internal.mp e.property).1
        (XY.Current.mem_internal.mp f.property).1 (Prod.mk.inj he).1⟩
  refine ⟨κ, fun e => ⟨rfl, ?_, le_rfl⟩⟩
  change Region.place z e.val.1 +
    StatisticalMechanics.PhaseDiagram.Threshold.project P (Pi.single e.val.2 1) =
      Region.place z (e.val.1 + Pi.single e.val.2 1)
  rw [Region.place, Region.place, map_add, add_right_comm]

section Charge

open Bridge.Prediction (restrictRadii restricted_fourier)
open Bridge.Chain.Signed (environment)
open NonGaussian.Threshold (betaChi_pos)

variable {I E : Type} [Fintype I] [Fintype E] {g : Bridge.Graph I E}
    {P : Site → I} {q : I → ℝ} {Z Λ : Finset Site}

/-- Exterior radii vanish in the auxiliary free volume. Only the
chart edges enter the comparison on the right. -/
theorem Inside.charge (h : Inside g P Z) (hi : Set.InjOn P Z)
    (hc : ∀ x ∈ Z, q (P x) = 1) (hs : Z ⊆ Λ)
    (p : XY.Charge ↥Z) (a : XY.Charge ↥Λ) (b : XY.Charge I)
    (ha : ∀ z : ↥Λ → Circle, p (fun x => z ⟨x.val, hs x.property⟩) = a z)
    (hb : ∀ z : I → Circle, p (fun x => z (P x.val)) = b z) :
    XY.fourier (freeGraph betaChi_pos.le Λ).charge
      ((freeGraph betaChi_pos.le Λ).weaken (restrictRadii Λ Z)) a ≤
        XY.fourier g.charge (g.weaken q) b := by
  let ι : ↥Z ↪ I := ⟨fun x => P x.val, fun x y hxy =>
    Subtype.ext (hi x.property y.property hxy)⟩
  have he : a = XY.extendCharge hs p := DFunLike.ext _ _ fun z => (ha z).symm
  rw [he, restricted_fourier, ← freeGraph_fourier betaChi_pos.le]
  obtain ⟨κ,hκ⟩ := h
  refine Label.Diagonal.Torus.embed_charge (freeGraph betaChi_pos.le Z) (environment g q)
    ι κ (fun e => (hκ e).1) (fun e => (hκ e).2.1) (fun e => ?_) p b hb
  change betaChi ≤ g.weaken q (κ e)
  obtain ⟨hl,hr⟩ := XY.Current.mem_internal.mp e.property
  rw [Bridge.Graph.weaken, (hκ e).1, (hκ e).2.1, hc _ hl, hc _ hr, Real.sqrt_one, mul_one, mul_one]
  exact (hκ e).2.2

end Charge

structure Guard (ν : ProbabilityMeasure (SpinConfiguration 2)) (M v : ℕ)
    (S : Arrival) (δ : ℝ) : Prop where
  nonneg : 0 ≤ S.q
  upper : S.q ≤ 1
  left : ∀ i, S.loc i ∈ region S.o (M*2^v) → S.P (S.loc i) = i
  right : ∀ x ∈ region S.o (M*2^v), S.loc (S.P x) = x
  clock : ∀ x ∈ region S.o (M*2^v), S.q (S.P x) = 1
  inside : Inside S.graph S.P (region S.o (M*2^v))
  strong : Weak.Strong ν (Relative.Weak.State.ofGraph S.graph 1 S.P) (frame S.o v) δ

def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ γ C : ℝ)
    (d v : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ S : Arrival, Guard ν (2^d) v S δ →
    S.Small ν ρ v (C*(2:ℝ)^(-γ*d))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M v : ℕ} {S : Arrival} {δ ε : ℝ}

theorem Guard.mono (h : Guard ν M v S δ) (hδ : 0 < δ) (he : δ ≤ ε) :
    Guard ν M v S ε :=
  { h with strong := h.strong.mono hδ he }

theorem Guard.panel_eq (h : Guard ν M v S δ) (hM : 16 ≤ M) :
    S.panel v = (frame S.o v).image S.P := by
  ext i
  rw [Arrival.mem_panel, Finset.mem_image]
  exact ⟨fun hi => ⟨_, hi, h.left _ (Arrival.panel_subset hM hi)⟩,
    fun ⟨x,hx,he⟩ => by rwa [← he,h.right x (Arrival.panel_subset hM hx)]⟩

theorem Guard.inj (h : Guard ν M v S δ) : Set.InjOn S.P (region S.o (M*2^v)) :=
  fun x hx y hy he => (h.right x hx).symm.trans ((congrArg S.loc he).trans (h.right y hy))

theorem Guard.clean (h : Guard ν M v S δ) (hM : 16 ≤ M) (i : S.I) (hi : i ∈ S.panel v) :
    S.q i = 1 := by
  have hx := Arrival.panel_subset hM (Arrival.mem_panel.mp hi)
  simpa only [h.left i hx] using h.clock _ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin
end
