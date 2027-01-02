module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Factor
import Mathlib.Tactic.Positivity

/-! Transport the normalized child and raised parent references to either measured color. Only the parent incurs the small forward error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d k n n' : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {r s M B E Z : ℝ} {a b : Direction}
    {p u : Site}
local notation "S" => box (extentBox m j)

open Exchange.Projection (Bounds Link Projected)
variable {q : Bounds k} {x₀ x₁ x₂ : Point K j d}

open Expense (Marked Commutes Invariant Colored)
open Exchange.Projection (Bounds)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {i₀ : ℕ} {t : ℤ} {x : X}
    {η : ℝ} {i : Fin 2} {T : Finset Site}
    {Y : Signal.Mark → ℕ × Finset Site} {c c' : Signal.Mark}
    {h : Distance m d c.2.1 c'.2.1}

omit [Fintype A] in
theorem label (hm : Marked β mark) (z : Site) (v : Direction) (k : ℕ) :
    Colored (Expense.action β {z}) k (fun i => Lift.at_site z (Lift.read mark v i)) :=
  Axis.scale_colors (parent_color hm z k) v

theorem Point.raised_at (p : Point K j d) {z : Site} (h : p.parent = z)
    (e : Entry.support K (0,{z}) ⊆ S) (m₀ : Fin 2 → A → ℝ) (v : Direction) (i : Fin 2) :
    p.raised m₀ v i = report (sample K _ e) (Lift.at_site z (Lift.read m₀ v i)) := by
  subst z
  rfl

set_option maxHeartbeats 1600000 in
theorem child_reference (hb : Baseline U i₀ t) (hv : Consistent U i₀ t) (x : X)
    (hm : Marked β mark)
    (hq : ∀ g : Group3, g.1 = 1 → Invariant (table hb S x) k (Expense.action β S g))
    (hp : 0 < Profile.base (Profile.test U i₀ t (Leaf.pair K Y mark c')))
    (hz : x₀.parent = 0) (hu : x₁.parent = axis c.2.1)
    (h : Distance m d c.2.1 c'.2.1) (i : Fin 2) (r : ℝ) :
    let a := Leaf.normalizer K Y mark U i₀ t x c'
    testNorm k r ((table hb S x).law
      (x₀.field mark a i (origin m)*x₁.field mark a i (endOffset h))-1) = 0 := by
  intro v
  have h₁ : x₀.loc (origin m) = 0 := by rw [Point.loc_origin,hz,smul_zero]
  have h₂ : x₁.loc (endOffset h) = axis c'.2.1 := by
    rw [Point.loc,hu]
    change width m • axis c.2.1 + (axis c'.2.1-width m • axis c.2.1) = _
    rw [add_comm,sub_add_cancel]
  have hs : (0:Site) ∈ S := h₁ ▸ (show x₀.loc (origin m) ∈ S from (x₀.child _).property)
  have ht : axis c'.2.1 ∈ S := h₂ ▸ (show x₁.loc (endOffset h) ∈ S from (x₁.child _).property)
  let p : ↥S := ⟨0,hs⟩
  let q : ↥S := ⟨axis c'.2.1,ht⟩
  have hf : Colored (fun g => β g) k (Lift.read mark v) := Axis.scale_colors (hm.source k) v
  rw [Point.field,Point.field,show x₀.child (origin m) = p from Subtype.ext h₁,
    show x₁.child (endOffset h) = q from Subtype.ext h₂]
  exact Axis.reference i hq (fun g _ => Expense.point_action (β g) p)
    (fun g _ => Expense.point_action (β g) q) hf hf (Lift.reference hb hv x hs ht hp) r

variable [Nonempty A]

set_option maxHeartbeats 2000000 in
theorem parent_reference (hp : Baseline U i₀ t) (hq : Baseline U i₀ (t+1))
    (hv : Consistent U i₀ t) (hv' : Consistent U i₀ (t+1))
    (hm : Marked β mark) (hK : Respects β K)
    (hs : ∀ g : Group3, g.1 = 1 → Invariant (table hp S x) k (Expense.action β S g))
    {N : ℕ} (ha : Survey.Advances K (U t) (U (t+1)) i₀ x k N η)
    (hb : T ⊆ box N) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h₀ : (0:Site) ∈ T) (h₁ : axis c.2.1 ∈ T) (he : (0:Site) ≠ axis c.2.1)
    (hz : 0 < Profile.base (Profile.test U i₀ (t+1) (Leaf.pair K Y mark c)))
    (hl : ∀ z, testNorm k r (Lift.read mark (Leaf.normalizer K Y mark U i₀ (t+1) x c) 0 z) ≤ M)
    (hx : x₀.parent = 0) (hy : x₁.parent = axis c.2.1) (i : Fin 2) :
    let b := Leaf.normalizer K Y mark U i₀ (t+1) x c
    testNorm k r ((table hp S x).law (x₀.raised mark b i*x₁.raised mark b i)-1) ≤
      ((k:ℝ)+1)*η*(M*M) := by
  intro v
  have hu : Entry.support K (0,{(0:Site)}) ⊆ S := hx ▸ x₀.letter.within
  have hd : Entry.support K (0,{axis c.2.1}) ⊆ S := hy ▸ x₁.letter.within
  have hf := Axis.paired_same i hs (fun _ hg => Expense.sample_action hK hg hu)
    (fun _ hg => Expense.sample_action hK hg hd)
    (label hm 0 v k) (label hm (axis c.2.1) v k)
  rw [x₀.raised_at hx hu,x₁.raised_at hy hd]
  exact (hf.test r).trans_le (Lift.parent_reference hp hq hv hv' ha hb hr hr' h₀ h₁ he hu hd hz hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station
end
