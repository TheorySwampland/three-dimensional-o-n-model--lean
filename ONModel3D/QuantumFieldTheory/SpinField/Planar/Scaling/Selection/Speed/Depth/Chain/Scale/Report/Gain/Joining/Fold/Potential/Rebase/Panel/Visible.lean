module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Panel.Next
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Gate.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Recorded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Gate.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Pin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the measured panel and the sparse row on the same set of sites, including the actual central calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel

section

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Perturb.Pick (evaluate)
open Actual.Update.Power (Form)
open Residual (scale_slice time_limit)

open Actual.Overlap.Interpolation (whole)
open Actual.Residual (absorb_nat)
open Posterior (crop)
open Meet.Reading (project)
open Chain.Scale.Report (layers)
open PowerSeries WordJet
variable {U : ℤ → Reference.Expansion ℕ A X} {s n k b N : ℕ} {x : X}
    {W : Finset Site}

section

def panel (s : ℕ) (x : X) {n : ℕ} (hn : n ≤ S s) {W : Finset Site}
    (h : W ⊆ box n) (f : (↥W → A) → Direction) :=
  Actual.Ancestor.Advance.panel_read hκ p.lower p.F s x (p.R s) hn (f ∘ project h)

def Displayed (p : Profile v g w Z D hκ r f S χ) (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ k, ∀ᶠ s in g, ∀ x : X, ∀ {n : ℕ} (hn : n ≤ S s),
    ∀ {W : Finset Site} (h : W ⊆ box n), Terms k (panel p s x hn h) (row U s x W)

variable [FiniteDimensional ℝ X]

def centerWords (s : ℕ) :=
  Lag.Panel.localWords (Actual.Test.sample (Z s) (positive (p.hz s) hκ)).law
    (Actual.measured_rows (Jet.row p.R p.F) s)

set_option maxHeartbeats 1800000 in
theorem shown (hv : ∀ k : ℕ, ∀ᶠ s in g, ∀ W a,
    Lag.Align.Through k (U 0 W a s) (centerWords p s 0 W a 0)) : Displayed p U := by
  intro k
  filter_upwards [hv k,Lag.Panel.shows p k,p.geometry.positions] with s hv ht hs
  let Q := Actual.Test.sample (Z s) (positive (p.hz s) hκ)
  have he : Update.average Q.positive (S s) =
      Update.average (positive (p.lower s (p.R s)) hκ) (S s) := by
    have h : ∀ {q₁ q₂ : Letters A} (a : ∀ S z, 0 < entries q₁ S z)
        (b : ∀ S z, 0 < entries q₂ S z), q₁ = q₂ →
        Update.average a (S s) = Update.average b (S s) := by
      intro q₁ q₂ a b e
      subst q₂
      rfl
    exact h _ _ (congrArg Z hs.symm)
  intro x n hn W h f i hi
  have hu := ht.signed_read Q x f h hn 0 i hi
  rw [he] at hu
  refine hu.symm.trans ?_
  rw [Lag.Panel.reading_terms]
  refine sum_congr rfl fun j hj => ?_
  rw [Lag.read,map_sum,row_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_mul_C,Magnetic.Word.Profile.ray,coeff_mk,hv W a (i-j) ((Nat.sub_le ..).trans hi)]
  rfl

end

section

open Actual.Ancestor.Insert (pair)
open Actual.Ancestor.Advance (panel_read)
open Actual.Whitney.Dual (gate)
open Actual.Reverse (normAt Test)
open Chain.Scale.Report.Gain.Carrier.Spin (cut_bound)
variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {u : ℕ}

omit [FiniteDimensional ℝ X] in
theorem physical (i : I) (s : ℕ) (x : X) (hn : n ≤ S s) (hu : u ≤ n)
    (h : box u ⊆ W) (hW : W ⊆ box n) (f : (↥W → A) → ℝ) :
    pair (panel_read hκ p.lower p.F s x (p.R s) hn) (f ∘ project hW)
      (crop hu (Cell.value hκ p.lower (d.columnAt (B i)) s x (p.R s) u)) =
    pair (panel p s x hn hW) f (Gate.value p d i s x u ∘ project h) := by
  rw [d.columnAt_basis,Adjacent.Evaluation.centered]
  rfl

open Gate (value)

set_option maxHeartbeats 2200000 in
omit [FiniteDimensional ℝ X] in
theorem physical_compare {M : ℕ} {L c t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hL : 0 < L)
    (hl : L*t ≤ 1) (h₀ : omitted k L t + (Panel.compared k M t + omitted k L t) ≤ t^M)
    (hprice : count k * (t⁻¹ * (4*t^(M+8))) ≤ t^(M+5))
    (i : I) (s : ℕ) (x y : X) (hn : n ≤ S s) (hn' : n ≤ S (s+1)) (hu : u ≤ n)
    (h : box u ⊆ W) (hW : W ⊆ box n) (f : (↥W → A) → ℝ) (hf : ∀ z, |f z| ≤ 1)
    (hp : ∀ L x, 0 < entries (Z (s+1)) L x) (hq : ∀ L x, 0 < entries (Z s) L x)
    (he : Terms k (panel p (s+1) x hn' hW) (row U (s+1) x W))
    (he' : Terms k (panel p s y hn hW) (row U s y W))
    (hr : Acts hp W (row U (s+1) x W) k t⁻¹ (L*t))
    (hr' : Acts hq W (row U s y W) k t⁻¹ (L*t))
    (hs : Similar (total (row U (s+1) x W) k) (total (row U s y W) k) (t^(M+6)))
    (hg : ∀ j ≤ k, normAt (Z (s+1)) 2 (fun z => coeff j (value p d i (s+1) x u z)) ≤
      t⁻¹*(L*t)^j)
    (hg' : ∀ j ≤ k, normAt (Z s) 2 (fun z => coeff j (value p d i s y u z)) ≤
      t⁻¹*(L*t)^j)
    (hc : let g := sumWord (value p d i (s+1) x u) k
      normAt (Z (s+1)) 2 (g-trim t g) ≤ t^(M+8))
    (hd : ∀ v : Test A u, (∀ z, |v z| ≤ t⁻¹) →
      normAt (Z s) 2 (gate (Z (s+1)) (Z s) u v-v) ≤ t^(M+8))
    (ha : normAt (Z s) 2 (sumWord (value p d i s y u) k + c • 1 -
      gate (Z (s+1)) (Z s) u (sumWord (value p d i (s+1) x u) k)) ≤ t^(M+8)) :
    |whole k (pair (panel_read hκ p.lower p.F (s+1) x (p.R (s+1)) hn') (f ∘ project hW)
      (crop hu (Cell.value hκ p.lower (d.columnAt (B i)) (s+1) x (p.R (s+1)) u))) -
     whole k (pair (panel_read hκ p.lower p.F s y (p.R s) hn) (f ∘ project hW)
      (crop hu (Cell.value hκ p.lower (d.columnAt (B i)) s y (p.R s) u)))| ≤ t^M := by
  rw [physical p d i _ _ _ hu h hW,physical p d i _ _ _ hu h hW]
  exact compare ht ht' hL hl h₀ hprice h hp hq he he' hf hr hr' hs hg hg' hc
    (hd _ (fun _ => cut_bound (inv_pos.mpr ht).le _)) ha

end

end

section

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Interpolation (whole)
open scoped Classical

variable {k d n : ℕ} {C₀ D E r : ℝ}

open Reference MeasureTheory
open Meet.Reading (positive project Hilbert)
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment NormLE)
open Actual.Reverse (normAt)
open Magnetic.Word.Probe (Reads)
open Recovery.Letter (Word)
open Real (exp)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {x : X} {s u : ℕ} {S : Finset Site}

open Filter Asymptotics
open Meet (PositiveScale window depth)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Ancestor.Shift.Scale (radius)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
variable {m b q M : ℕ} {K : Channel (width m) A} {l : Filter ℕ}
    {w : ℕ → ℝ} {δ : ℕ → X}

theorem region (hw : PositiveScale l w) (b q : ℕ) :
    ∀ᶠ s in l, ∀ n ≤ radius w b s, ∀ u : ℕ, (u:ℝ) ≤ window w s^q →
      ∀ T : Finset Site, T.card ≤ b → box u ∪ T ⊆ box n → Region w b (q*3+1) s (box u ∪ T) := by
  filter_upwards [hw.large,hw.window_top.eventually_ge_atTop (27+b:ℝ)]
    with s hs hx n hn u hu T hT h
  refine ⟨h.trans (Critical.Cut.box_subset hn),?_⟩
  have ht := Nat.cast_le (α := ℝ) |>.mpr ((card_union_le (box u) T).trans
    (Nat.add_le_add_left hT _))
  rw [box_card] at ht
  push_cast at ht
  have hv : 1 ≤ window w s^q := one_le_pow₀ hs
  have hd : 2*(u:ℝ)+1 ≤ 3*window w s^q := by linarith only [hu,hv]
  rw [pow_succ,pow_mul]
  refine ht.trans ((add_le_add (pow_le_pow_left₀ (by positivity) hd 3)
    (le_mul_of_one_le_left (Nat.cast_nonneg b) (one_le_pow₀ hv (n := 3)))).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (window w s^q)^3))
  ring

theorem sensed (K : Channel (width m) A) (h : S.card ≤ u) :
    Magnetic.Word.Survey.Sensed K u 0
      (Magnetic.Word.Route.point (id : (↥S → A) → ↥S → A)).mass := by
  let F := Magnetic.Word.Route.point (id : (↥S → A) → ↥S → A)
  rw [Magnetic.Word.Survey.Sensed]
  exact ⟨S,Subset.rfl,h,F.mass,⟨F.nonneg,F.one⟩,rfl⟩

theorem identity (f : (↥S → A) → ℝ) :
    (fun y => ∑ z, (Magnetic.Word.Route.point
      (id : (↥S → A) → ↥S → A)).mass y z * f z) = f := by
  funext y
  simp [Magnetic.Word.Route.point,ite_mul]

theorem similar (hw : PositiveScale l w)
    (hs : Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Sparse l w δ K U) (b q M : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ s in l, ∀ S, Region w b q s S → ∀ x, ‖x‖ ≤ w s →
      Similar (total (row U (s+1) x S) k) (total (row U s (δ s+x) S) k) (w s^M) := by
  filter_upwards [hs (b+1) q M 1 one_pos] with k hk
  filter_upwards [hk,hw.large] with s hk hw S hS x hx f hf
  have hp := zero_le_one.trans hw
  have hi : 1 ≤ ((b+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos b
  have hd := (le_mul_of_one_le_left hp hi).trans (Meet.lower_depth w (b+1) s)
  have h₀ : S.card ≤ depth w (b+1) s ^ q := by
    exact_mod_cast hS.2.trans (pow_le_pow_left₀ hp hd q)
  have hz : ((0:ℤ).natAbs:ℝ) ≤ ((b+1:ℕ):ℝ)*window w s := by
    simpa only [Int.natAbs_zero,Nat.cast_zero] using
      mul_nonneg (Nat.cast_nonneg (b+1)) hp
  have h := hk 0 hz S (hS.1.trans (Critical.Cut.box_subset (Nat.ceil_mono
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ b)) hp)))))
    _ 0 (Nat.zero_le _) (sensed K h₀) f hf x (by simpa only [one_mul] using hx)
  dsimp only at h
  rw [identity] at h
  rw [abs_sub_comm,total_apply,total_apply]
  simpa only [test] using h

end

section

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Selection.Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    {C : Calibration hν ε δ M st l w Z hκ r f}
    [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Reference.Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Reference.Family V.K st.coordinates.detector φ sensor src
      (Magnetic.Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Magnetic.Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (a : C.Reading J n Φ hT)

theorem visible : Displayed (Exact.profile C) (C.words J a.R) :=
  shown (Exact.profile C) (Whitney.Insert.pinned a)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel
end
