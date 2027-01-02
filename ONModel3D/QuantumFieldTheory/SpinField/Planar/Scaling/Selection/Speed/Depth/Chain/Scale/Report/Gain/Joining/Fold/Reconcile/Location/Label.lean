module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Pattern

/-! The reference length determines the cut index before any rounding. A physical label therefore has at most one measured interpretation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Location

open Network Network.Flow Network.Flow.Mark Finset PowerSeries
open WordJet (Direction)
open Critical (Spacing)
open Relay.Layout (level)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}
    {d r : Spacing} {i n : ℕ} {V : ℕ → Point 2 → Fin 2 → Ω → Direction}

structure Index (b : Book κ) (n : ℕ) where
  index : ℕ
  valid : index ≤ n
  point : Point 2
  bound : radius point ≤ 4
  member : point ∈ positions b
  color : Fin 2

def sphere (F : Frame κ) (d r : Spacing) (i : ℕ) : Sphere :=
  (0,d*Relay.Layout.level F.ratio r i)

def label (F : Frame κ) (d r : Spacing) (x : Index b n) : Leg :=
  let q := sphere F d r x.index
  (q.1+q.2.val • x.point,b.unit*q.2,x.color)

omit [Fintype κ] in
theorem unique_level {i k : ℕ} (h : (sphere F d r i).2.val = (sphere F d r k).2.val) :
    i = k := by
  change d.val * (F.ratio.val^i * r.val) = d.val * (F.ratio.val^k * r.val) at h
  exact (pow_right_strictMono₀ (one_lt_pow₀ F.period_gt F.long_pos)).injective
    (mul_right_cancel₀ r.property.ne' (mul_left_cancel₀ d.property.ne' h))

theorem injective (F : Frame κ) (d r : Spacing) :
    Function.Injective (label (b := b) (n := n) F d r) := by
  rintro ⟨i,hi,y,hy,hm,c⟩ ⟨k,hk,z,hz,hl,e⟩ h
  have hs : b.unit.val * (sphere F d r i).2.val = b.unit.val * (sphere F d r k).2.val :=
    congrArg (fun a : Leg => a.2.1.val) h
  have he := unique_level (mul_left_cancel₀ b.unit.property.ne' hs)
  subst k
  have hp : (sphere F d r i).1 + (sphere F d r i).2.val • y =
      (sphere F d r i).1 + (sphere F d r i).2.val • z := congrArg Prod.fst h
  have hf := smul_right_injective _ (sphere F d r i).2.property.ne' (add_left_cancel hp)
  have hc : c = e := congrArg (fun a : Leg => a.2.2) h
  subst z e
  rfl

def known (F : Frame κ) (b : Book κ) (d r : Spacing) (n : ℕ) (z : Leg) : Prop :=
  ∃ x : Index b n, label F d r x = z

def assign (F : Frame κ) (b : Book κ) (d r : Spacing) (n : ℕ)
    (V : ℕ → Point 2 → Fin 2 → Ω → Direction) (z : Leg) : Ω → Direction :=
  if h : known F b d r n z then V h.choose.index h.choose.point h.choose.color else 0

theorem assigned (F : Frame κ) (d r : Spacing) (V : ℕ → Point 2 → Fin 2 → Ω → Direction)
    (x : Index b n) :
    assign F b d r n V (label F d r x) = V x.index x.point x.color := by
  have h : known F b d r n (label F d r x) := ⟨x,rfl⟩
  rw [assign,dite_eq_left h,injective F d r h.choose_spec]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Location
end
