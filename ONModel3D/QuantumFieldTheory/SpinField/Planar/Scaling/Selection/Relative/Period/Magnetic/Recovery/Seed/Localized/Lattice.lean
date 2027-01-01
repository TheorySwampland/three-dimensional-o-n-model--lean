module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Sight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Blank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Slide
import Mathlib.Tactic.Linarith

/-! Observe the same packed central test and satellites before and after replacement. All finite identities are taken at one lattice depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open MvPowerSeries
open Slot (point)
open Initial.Window (shrink)
open Cylinder (extent)
open Letter.Period.Magnetic.Short (snap)
open Selection.Return.Local.Smooth (sites)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {γ : ℝ}
    {M m p : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    (r : Room F q η γ)
    {U : Values n (A → Mass F q)} {g : Fin 2 → A → ℝ} {law : Letter.Pattern A → Jet ℂ n}

def Reads (U : Values n (A → Mass F q)) (law : Letter.Pattern A → Jet ℂ n) :=
  ∃ h₀ : 0 < q, ∀ t : Letter.Pattern A, Local.read (multiply n
    ((Cylinder.layout F t.1 h₀ r.upper).product η r.fit.one r.upper)
    (fun i => Local.letter U (t.2 (t.1.equivFin.symm i))))
      (Local.openTest hn ψ r.fit.one r.upper η o y) = law t

variable (hy : AnalyticAt ℝ y 0) (hr : Initial.Place.Invariant F (Full.printed ψ η o y))
    (he : Reads hn ψ (o := o) (y := y) r U law)
    (b : Beam r (exteriorRead hn ψ r.fit.one r.upper η o y) U g)
    (s : Sight F q n)

local notation "Υ" => pack η r.fit.one r.upper U

def cylinder (s : Sight F q n) (g : Fin 2 → A → ℝ) (law : Letter.Pattern A → Jet ℂ n)
    (m d : ℕ) :=
  let z := sites (snap m d s.x)
  test (fun v : ↥(extentOf z) → A => ∏ i, g (s.c i) (v (ticket z i))) law

theorem pack_congr {E : Finset Site} (H : (↥E → A) → Jet ℂ n)
    {i j : ℕ} {hi : (scale F i).val * (extent E + q) ≤ q}
    {hj : (scale F j).val * (extent E + q) ≤ q} (h : i = j) :
    Υ E i hi H = Υ E j hj H := by
  subst i
  rfl

include hy hr he

set_option maxHeartbeats 800000 in
theorem exact_grid {E : Finset Site} (H : (↥E → A) → Jet ℂ n) {d : ℕ}
    (hj : s.j ≤ p*d) (hf : (scale F (p*d)).val * (extent E + q) ≤ q)
    (hx : ∀ i, s.plan.rounded m d i =
      (scale F (p*d)).val • embed (sites (snap m d s.x) i)) :
    s.sampleAt b m p d (Υ E (p*d) hf H) =
      s.dual (((b.factor^p)^d)^s.size * cylinder s g (insertAt law H 0) m d) := by
  obtain ⟨h₀,hs⟩ := he
  have ha := s.plan.fit m d
  obtain ⟨hi,hd⟩ := ha.lattice hx hf
  rw [s.sampleAt_eq,b.measured s.j (Full.chart hn ψ r.fit.one r.upper η o hy) hr ha,← pow_mul b.factor p d]
  refine congrArg s.dual (congrArg (_ * ·) ?_)
  have hh := Nat.add_sub_of_le hj
  have hf' : (scale F (s.j+(p*d-s.j))).val * (extent E + q) ≤ q := by rw [hh]; exact hf
  have hp : Υ E (p*d) hf H = Υ E (s.j+(p*d-s.j)) hf' H := by
    exact pack_congr r H hh.symm
  rw [hp]
  exact graph_test hn ψ r U law hy hr h₀ hs ha (p*d-s.j) hf' H hi hd
    (by rw [hh]; exact hx) g s.c

set_option maxHeartbeats 800000 in
theorem exact_packed (hb : 1 < (width m : ℝ)) (hp : 0 < p)
    (hB : F.ratio.val^p = (width m : ℝ))
    {E : Finset Site} (H : (↥E → A) → Jet ℂ n)
    (d : ℕ) (hf : (scale F (p*d)).val * (extent E + q) ≤ q) :
    ∀ᶠ i in atTop, s.sampleAt b m p (d+i)
      (shrinkJet r (p*i) (Υ E (p*d) hf H)) =
      s.dual (((b.factor^p)^(d+i))^s.size * cylinder s g (insertAt law H 0) m (d+i)) := by
  have h₀ := s.plan.positive
  have hg : Tendsto (fun i => d+i) atTop atTop := tendsto_atTop_mono
    (fun i => Nat.le_add_left i d) tendsto_id
  filter_upwards [hg.eventually (s.plan.coordinates hb hB),hg.eventually
    (eventually_ge_atTop s.j)] with i hx hi
  have hf' := fits_add E (p*d) (p*i) hf h₀.le
  have hf'' : (scale F (p*(d+i))).val * (extent E + q) ≤ q := by rw [mul_add p d i]; exact hf'
  have hu : shrinkJet r (p*i) (Υ E (p*d) hf H) = Υ E (p*(d+i)) hf'' H := by
    refine (shrink_pack r U E (p*d) (p*i) hf hf' H).trans ?_
    exact pack_congr r H (mul_add p d i).symm
  rw [hu]
  exact exact_grid hn ψ r hy hr he b s H (hi.trans (Nat.le_mul_of_pos_left _ hp)) hf'' hx

theorem exact_empty (hb : 1 < (width m : ℝ)) (hp : 0 < p)
    (hB : F.ratio.val^p = (width m : ℝ)) :
    ∀ᶠ d in atTop, s.sampleAt b m p d
      (Power.pure 1 (point η (Initial.Place.blank F q))) =
      s.dual (((b.factor^p)^d)^s.size * cylinder s g law m d) := by
  filter_upwards [s.plan.coordinates hb hB,eventually_ge_atTop s.j] with d hx hd
  have hf := empty_fits (F := F) (j := p*d) s.plan.positive.le
  have ht := exact_grid hn ψ r hy hr he b s (fun _ : ↥(∅ : Finset Site) → A => 1)
    (hd.trans (Nat.le_mul_of_pos_left _ hp)) hf hx
  rw [empty_pack,empty_test] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
