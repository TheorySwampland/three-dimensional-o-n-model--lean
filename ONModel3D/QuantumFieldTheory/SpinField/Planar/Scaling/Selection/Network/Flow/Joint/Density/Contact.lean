module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Respond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Motor

/-! Read each signed contact term at the same rooted word without moving its point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {N : Tuning κ} (A : Motor F N r o)

local notation "H₀" => F.halo N A.density A.density_weight A.zeroth A.zeroth_weight
local notation "K₀" => F.contactTerm N A.dual A.dual_weight H₀ A.near A.near_weight
  A.zeroth A.first A.zeroth_weight A.first_weight
local notation "W₀" => π ∘ read o u x D M (F.husks N A.zeroth A.zeroth_weight)
local notation "R₀" => colors D M π T u x A.near

variable (hK : 1 ≤ F.bound) (t : Rooted)

def charged :=
  F.charge (F.act A.dual A.dual_weight
    (A.near.pull (fun q : κ × (Fin 2 × Fin r) => (.inl q.1,q.2)) .of_discrete)
    (Symbol.pull_one A.near_weight _ _)) rfl

include hx h₀ hK

theorem contact_halo :
    result D M π T u x (K₀ none) t = result D M π T u x H₀ t := by
  rw [Frame.contactTerm,← one_smul ℝ (result D M π T u x H₀ t)]
  apply result_scale D M π T hx h₀
  intro i V
  exact paid V _ _ _ _ _ (Room.same_weight (F.rest r)
    (m := fun _ => 1) (p := (t,i)) (abs_one.trans_le hK))

theorem contact_point (c : Fin 2) :
    result D M π T u x (K₀ (some (.inl c))) t =
      -((W₀) (t.1,t.2.1,c) * R₀ t.2.2 (.inr c)) := by
  let X := A.near.pull (fun q : Unit × Fin r => (Sum.inr c,t.2.2,q.2)) .of_discrete
  change _ = -(π (read o u x D M (F.husks N A.zeroth A.zeroth_weight)
    (t.1,t.2.1,c)) * result D M π T u x X ())
  rw [Frame.contactTerm,← neg_one_smul ℝ (π _ * result D M π T u x X ())]
  apply result_product D M π T hx h₀ _ _ _ _ _
    (analytic o u hx h₀ (F.husks N A.zeroth A.zeroth_weight) (t.1,t.2.1,c))
  intro i z
  exact paid (chart o u x z) _ _ _ _ _ (Room.same_weight (F.rest r)
    (m := fun _ => -1) (p := (t,i)) (by rw [abs_neg,abs_one]; exact hK))

theorem contact_end (k : Fin F.ends.count) :
    result D M π T u x (K₀ (some (.inr k))) t =
      π (read o u x D M (F.stems N k A.first A.first_weight) t) *
        colors D M π T u x (charged A) t.2.2 k := by
  let X := (charged A).pull (fun q : Unit × Fin r => (k,t.2.2,q.2)) .of_discrete
  rw [Frame.contactTerm,← one_smul ℝ (π _ * colors D M π T u x (charged A) t.2.2 k)]
  apply result_product D M π T hx h₀ _ _ X () _
    (analytic o u hx h₀ (F.stems N k A.first A.first_weight) t)
  intro i z
  exact paid (chart o u x z) _ _ _ _ _ (Room.same_weight (F.rest r)
    (m := fun _ => 1) (p := (t,i)) (abs_one.trans_le hK))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
