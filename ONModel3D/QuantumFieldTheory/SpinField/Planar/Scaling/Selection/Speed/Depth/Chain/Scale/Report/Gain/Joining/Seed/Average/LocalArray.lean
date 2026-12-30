module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent

/-! Allow different finite predictions at every site before taking spatial averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}

/-- The common rate in all translated large-box trials. -/
structure Tariff where
  M : ℕ
  core : ℕ
  start : ℕ
  K : ℝ
  k : ℕ
  c : ℝ

def Tariff.price (t : Tariff) (L R : ℕ) := t.K*(1+(R:ℝ))^t.k*exp (-(t.c*L))

abbrev Layers (A : Type) := ∀ r, Word A r → ℝ

abbrev LocalArray (A : Type) := Site → Layers A

def area (F : LocalArray A) (v : Site) (L n : ℕ) (x : Word A R) : ℝ :=
  ∑ i ∈ box n, partialField (F (v+i)) (3*L) (Reference.shift i (Carrier.extend x))

def loss (p : Letters A) (F : LocalArray A) (v : Site) (L n : ℕ) (x z : Word A R) : ℝ :=
  area F v L n x - area F v L n z - log (entries p (box R) x / entries p (box R) z)

def Bill (p : Letters A) (F : LocalArray A) (v : Site) (M L R : ℕ) (η : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ ξ : Word A (8*R) → Word A (8*R) → ℝ,
    Reflect.Trial.Admissible p (M*L^4) (2*R) (3*R+2*L) D ξ →
    payment ξ (fun x z => max 0 (loss p F v L (3*R+2*L) x z)) ≤ D*η

/-- The limiting letter law need not yet have a translation-invariant array of predictions. -/
structure Valid (p : Letters A) (t : Tariff) (k : ℕ) (d D : ℝ) (F : LocalArray A) : Prop where
  tail : ∀ v, Decays p k d D (F v)
  trial : ∀ v L, t.start ≤ L → ∀ R, t.core*L^4 ≤ R → Bill p F v t.M L R (t.price L R)

variable {t : Tariff} {F : LocalArray A}

theorem Valid.move (h : Valid p t k d D F) (w : Site) :
    Valid p t k d D (fun v => F (w+v)) := by
  refine ⟨fun v => h.tail _,?_⟩
  intro v L hL R hR
  simpa only [Bill,loss,area,add_assoc] using h.trial (w+v) L hL R hR

theorem Valid.whole (h : Valid p t k d D F) (hs : ∀ v, F v = F 0) :
    Trial.Whole p (F 0) t.M t.core t.start t.K t.k t.c := by
  intro L hL R hR
  have ha : F = fun _ => F 0 := funext hs
  have h₁ := h.trial 0 L hL R hR
  rw [ha] at h₁
  exact h₁

end Seed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
