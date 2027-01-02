module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Select

/-! Apply the measured real identities at one actual position of
the book. The displayed readings are the ones charged in the two
exterior replacements, also when the position is a parent label. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Finset Real Reference WordJet PowerSeries Network
open TreeJet (Baseline Consistent table Model StableLaw Transferable)
open Exchange.Cost (Rate)
open Exchange.Lift (read at_site)
open QFTInfra.Foundation (Point radius)
open Restore (positions)
open Restore.Terminal (parent point_mem parent_mem reserve parent_dist)
open Layout (Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open scoped Classical

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i n₀ s k P : ℕ} {p : Site} {R ρ r : Spacing}
    {δ χ D A₀ ε : ℝ} {t : Rate k} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {lab : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X} {x : X} {q₀ q₁ : Letters A}
    {g₁ g₀ : Readout A ℝ m N j ρ}
    (h : Layout.Context K N j B n p R ρ F b δ r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m)
    (hb : Baseline U s (-(j:ℤ)))

local notation "v" => Layout.level F.ratio r i
local notation "Q" => table hb (Layout.domain m j) x
local notation "l" => (-(j:ℤ))
local notation "d" => Wedge.tolerance k
local notation "H" => TreeJet.Layout.budget m N
local notation "N₀" => Layout.height b.unit (parent m v)
local notation "f₁" => child K Q lab U x s t N ρ
local notation "f₀" => raised K Q lab U x s t N ρ p N₀
local notation "F₁" => select k (Arm.test ε k j) χ g₁ f₁
local notation "F₀" => select k (Arm.test ε k j) χ g₀ f₀
local notation "M" => exp ((t.cap+2)*j)
local notation "η" => exp (-A₀*j)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem endpoint (hu : Consistent U s l)
    (he : ∀ T, Profile.base ∘ Profile.test U s l (S := T) = Meet.Mixing.mean q₁ T)
    (he' : ∀ T, Profile.base ∘ Profile.test U s (l+1) (S := T) = Meet.Mixing.mean q₀ T)
    (hr : Ready m j n₀ b.unit ρ v) (hz : Budget t j D A₀ ε χ) (hm : Moment t j P)
    (ht : Transferable K H j k (t.s j) d (t.τ j) Q)
    (hs : StableLaw K H j k (t.s j) d (t.τ j) Q)
    (hh : Samples hr hp h.interior hb x lab hz.late.bounds)
    (hg : Restore.Terminal.Exact h hi hp Q lab q₁ q₀ g₁ g₀)
    (hD : ∀ a o, |g₁ a o| ≤ D) (hD' : ∀ a o, |g₀ a o| ≤ D)
    {y : Point 2} (hy : radius y ≤ 4) (hpos : y ∈ positions b) (c : Fin 2) :
    let a := Layout.mark p b.unit v y c
    let z := Layout.point 0 (parent m v) y
    let h₀ := h.plan.zone i hi
    let e := h₀.foot hy
    let T := e.sample h.interior
    let V := Expense.pointKernel A ⟨a.1,point_mem e⟩
    let V' := TreeJet.Entry.sample K (0,{z}) (parent_mem e h.interior (reserve h₀) (parent_dist hp v y))
    let W := (TreeJet.Layout.outer m (j^N) (Layout.diameter ρ b.unit v) a.1 : Set Site)
    Leg Q T V W k 1 M η (read lab (divisor lab U s l x a.2.1) c) ((F₁) a) ∧
    Leg Q T V' W k 1 M η (at_site z (read lab (divisor lab U s (l+1) x N₀) c)) ((F₀) a) ∧
    (Scale m j v → (∑ o, (Q).charge T o * testNorm k 1 ((F₁) a o - (F₀) a o)^(P+1)) ≤
      exp (-(t.decay/2)*j)) := by
  intro a z h₀ e T V V' W
  let y₁ := read lab (divisor lab U s l x a.2.1) c
  let y₀ := at_site z (read lab (divisor lab U s (l+1) x N₀) c)
  have h₁ : g₁ a = (Q).average T V (fun i => coeff 0 (y₁ i)) :=
    (hg hy hpos c).1.trans (congrArg ((Q).average T V) (read_zero lab x he a.2.1 c).symm)
  have h₂ : g₀ a = (Q).average T V' (fun i => coeff 0 (y₀ i)) :=
    (hg hy hpos c).2.trans (congrArg ((Q).average T V') (raised_zero lab x he' N₀ c z).symm)
  have h₃ := hr.layer h₀ hp hy
  have h₄ := hr.location hp hy c
  have ha := h₃.combine (q := hz.late.bounds) (x := x) (C₀ := Scale m j v)
    (u := y₁) («v» := y₀) (K₀ := H) (y := z)
    h.interior hb hu (reserve h₀) (parent_dist hp v y)
    (le_refl H) ht hs (h₄.actual h.interior).letter.within (hh hy c) hz.removed
  have hw := (e.sensor h.interior).within
  exact evidence (a := a) (g₁ := g₁) (g₀ := g₀) («f₁» := f₁) («f₀» := f₀)
    («Q» := Q) (T := T) (V := V) (P := V') (U := W) (C₀ := Scale m j v)
    (u := y₁) («v» := y₀) (p := t) (r := P)
    hz hm ha.2.2 ha.1 ha.2.1 (child_eq K Q lab U x s t (a := a) hw (point_mem e))
    (raised_eq K Q lab U x s t (a := a) N₀ hw (parent_mem e h.interior (reserve h₀)
      (parent_dist hp v y)) (coarse_point m p v y)) h₁ h₂ (hD a) (hD' a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
