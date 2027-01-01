module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Anchor

/-! Geometric and numerical data needed to read a single insertion. Both branch costs are independent of the sampled table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {r : ℕ} {F : Frame κ} {N : Tuning κ}
    {K : ℝ} {p : Family × Sphere} {w : Family} {g : Sphere} {n : ℕ}

structure ClearAt (F : Frame κ) (w : Family) (g : Sphere) : Prop where
  legal : Legal F.protect F.ratio.val w.2
  tuned : F.Tuned w
  power : ∃ p : ℤ, g.2.val = F.period^p
  clear : ∀ i, g.2.val + F.protect * (w.2 i).last F.ratio.val <
      radius ((w.2 i).center - g.1) ∨
    radius ((w.2 i).center - g.1) + g.2.val < (w.2 i).hole F.protect

def tag (p : Family × Sphere) : Frame.Place 1 := (p.1,p.2,0)

def Charge (F : Frame κ) (K c : ℝ) (v w : Family) : Prop :=
  |c| * F.diagram.amp v * Real.exp (max 0 (F.diagram.size v - F.diagram.size w)) ≤
    K * F.diagram.amp w

def PairCharge (F : Frame κ) (K c : ℝ) (u v w : Family) : Prop :=
  |c| * (F.diagram.amp u * F.diagram.amp v) *
    Real.exp (max 0 (F.diagram.size u + F.diagram.size v - F.diagram.size w)) ≤
    K * F.diagram.amp w

structure Proper (F : Frame κ) (w : Family) : Prop where
  legal : Legal F.protect F.ratio.val w.2
  tuned : F.Tuned w

structure Terminal (F : Frame κ) (K : ℝ) (p : Family × Sphere) : Prop where
  clear : ClearAt F p.1 p.2
  limb : ∀ i n, Proper F (F.limb i (tag p,n))
  joined : ∀ i n, Proper F (join p.1 (F.limb i (tag p,n)))
  add : ∀ i n, Charge F K (F.swell n) (join p.1 (F.limb i (tag p,n))) (pad p.1 p.2)
  product : ∀ i n, PairCharge F K (-F.swell n) p.1 (F.limb i (tag p,n)) (pad p.1 p.2)

structure Opening (F : Frame κ) (K : ℝ) (P : Family × Sphere → Prop) (p : Family × Sphere) : Prop where
  proper : Proper F p.1
  power : ∃ a : ℤ, p.2.2.val = F.period^a
  mark : IsMark p.1 (firstMark F.protect F.ratio p)
  gate : ∃ a : ℤ, (F.gate (tag p)).2.val = F.period^a
  dropped : Proper F (F.dropped (tag p)).1
  closed : ∀ i k, Proper F (F.closed i k (tag p))
  dropPrice : Charge F K 1 (pad (F.dropped (tag p)).1 p.2) (pad p.1 p.2)
  splitPrice : ∀ i j k, tag p ∈ (cond k F.interior F.interiorᶜ) →
    PairCharge F K (-1) (pad (F.closed i k (tag p)) p.2) (F.closed j (!k) (tag p)) (pad p.1 p.2)
  dropNext : P ((F.dropped (tag p)).1,p.2)
  splitNext : ∀ i k, tag p ∈ (cond k F.interior F.interiorᶜ) → P (F.closed i k (tag p),p.2)

def Opens (F : Frame κ) (K : ℝ) : ℕ → Family × Sphere → Prop
  | 0, p => Terminal F K p
  | n+1, p => if tag p ∈ F.blocked then Opening F K (Opens F K n) p else Terminal F K p

structure SoundAt (F : Frame κ) (N : Tuning κ) (K : ℝ) (p : Family × Sphere) : Prop where
  proper : Proper F p.1
  power : ∃ a : ℤ, p.2.2.val = F.period^a
  bound : 1 ≤ K
  untouched : F.touched (tag p) = 0 → Opens F K N.depth p
  changePrice : F.touched (tag p) ≠ 0 →
    Charge F K (((F.finer N.finer).val⁻¹)^(F.touched (tag p)-1))
      (pad (F.yielded N.finer (tag p)).1 p.2) (pad p.1 p.2)
  changed : F.touched (tag p) ≠ 0 → Opens F K N.depth ((F.yielded N.finer (tag p)).1,p.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
