module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Panel.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Rebased
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Gate.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Select
import Mathlib.Tactic.Positivity

/-! Pass to the actual marked panel uniformly over the support, diameter and finite exterior tests. -/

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

section

variable {U : ℤ → Reference.Expansion ℕ A X} {s n k b N : ℕ} {x : X}
    {W : Finset Site}

open Actual.Ancestor.Insert (pair)
open Actual.Ancestor.Advance (panel_read)
open Actual.Whitney.Dual (gate)
open Actual.Reverse (normAt Test)
open Chain.Scale.Report.Gain.Carrier.Spin (cut_bound)
variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {u : ℕ}

open Gate (value)
open Actual.Ancestor.Shift.Scale (radius)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (next_time)
variable {q M : ℕ} {L : ℝ} {δ : ℕ → X}
    {A₀ : ℕ → ℝ} {T : ℕ → ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def Scope (δ : ℕ → X) (b q M k s : ℕ) (x : X) (i : I) : Prop :=
  ∀ n ≤ radius w b s, ∀ (hn : n ≤ S s) (hn' : n ≤ S (s+1)), ∀ {u : ℕ} (hu : u ≤ n),
    window w s^2 ≤ u → (u:ℝ) ≤ window w s^q →
    ∀ T : Finset Site, T.card ≤ b → ∀ hT : box u ∪ T ⊆ box n,
    ∀ f : (↥(box u ∪ T) → A) → ℝ, (∀ z, |f z| ≤ 1) →
    let F := f ∘ project hT
    let V := fun t y => crop hu (Cell.value hκ p.lower (d.columnAt (B i)) t y (p.R t) u)
    |whole k (pair (panel_read hκ p.lower p.F (s+1) x (p.R (s+1)) hn') F (V (s+1) x)) -
     whole k (pair (panel_read hκ p.lower p.F s (δ s+x) (p.R s) hn) F (V s (δ s+x)))| ≤ w s^M

omit [FiniteDimensional ℝ X] in
theorem rebased (h : ∀ b q M : ℕ, ∀ᶠ k in atTop, ∀ᶠ s in g, ∀ x : X, ‖x‖ ≤ w s →
    ∀ i, Scope p d δ b q M k s x i) :
    Lag.Panel.Rebased g w id d δ := by
  intro b q M
  filter_upwards [h b q M] with k hk
  filter_upwards [hk] with s hs n hn h h' u hu ha hb T ht hT f hf x hx i
  exact hs x hx i n hn h h' hu ha hb T ht hT f hf

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem domain (hw : PositiveScale g w) (hd : δ =O[g] w) :
    ∃ L > (0:ℝ), ∀ᶠ s in g, L*w s ≤ 1 ∧ ∀ x : X, ‖x‖ ≤ w s →
      ‖x‖ ≤ L*w s ∧ ‖δ s+x‖ ≤ L*w s := by
  obtain ⟨D,hD,h⟩ := hd.exists_pos
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [hw.pos,h.bound,(hw.zero.const_mul (D+1)).eventually_le_const
    (by simp : (D+1)*0 < 1)] with s hs h₀ h₁
  refine ⟨h₁,fun x hx => ⟨hx.trans (le_mul_of_one_le_left hs.le
    (le_add_of_nonneg_left hD.le)),(norm_add_le ..).trans ?_⟩⟩
  rw [Real.norm_of_nonneg hs.le] at h₀
  rw [add_mul,one_mul]
  exact add_le_add h₀ hx

end

section

variable {U : ℤ → Reference.Expansion ℕ A X} {s n k b N : ℕ} {x : ℕ → X}
    {W : Finset Site}

open Actual.Ancestor.Insert (pair)
open Actual.Ancestor.Advance (panel_read)
open Actual.Whitney.Dual (gate)
open Actual.Reverse (normAt Test)
open Chain.Scale.Report.Gain.Carrier.Spin (cut_bound)
variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {u : ℕ}

open Gate (value)
open Actual.Ancestor.Shift.Scale (radius)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (next_time)
variable {q M : ℕ} {L : ℝ} {δ : ℕ → X}
    {A₀ : ℕ → ℝ} {T : ℕ → ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem scope (hn : (fun s => w (s+1)) =O[g] w)
    (hT : Meet.Weight.Room g w A₀ T) (hs : Magnetic.Word.Trace.Source g T v.K (layers Z) U)
    (hv : Displayed p U) (hk : M+5 ≤ k) (i : I) (hx : ∀ᶠ s in g, ‖x s‖ ≤ w s)
    (hd : δ =O[g] w)
    (he : ∀ᶠ s in g, ∀ S, Region w b (q*3+1) s S → ∀ x, ‖x‖ ≤ w s →
      Similar (total (row U (s+1) x S) k) (total (row U s (δ s+x) S) k) (w s^(M+6)))
    (hf : ∀ᶠ s in g, ∀ u : ℕ, (u:ℝ) ≤ window w s^q → ∀ v : Test A u,
      (∀ z, |v z| ≤ (w s)⁻¹) →
      normAt (Z s) 2 (gate (Z (s+1)) (Z s) u v-v) ≤ w s^(M+8))
    (ha : ∀ᶠ s in g, ∃ c : ℝ, ∀ u : ℕ, window w s^2 ≤ u → (u:ℝ) ≤ window w s^q →
      normAt (Z s) 2 (sumWord (value p d i s (δ s+x s) u) k + c • 1 -
        gate (Z (s+1)) (Z s) u (sumWord (value p d i (s+1) (x s) u) k)) ≤ w s^(M+8)) :
    ∀ᶠ s in g, Scope p d δ b q M k s (x s) i := by
  have hw := p.axis.speed
  have ht := next_time hw p.axis.reserve
  obtain ⟨L,hL,hl⟩ := domain hw hd
  have h₀ := sparse hw hT hs p.positive v.interior b (q*3+1) k hL
  have h₁ := later hw p.axis.reserve hn hT hs p.positive v.interior b (q*3+1) k hL
  filter_upwards [hw.pos,hw.zero.eventually_le_const one_pos,hl,hx,hv k,ht.eventually (hv k),
    h₀,h₁,region hw b q,he,price hw hk L,payment hw k M,
    Gate.degree p d i k hw (show Tendsto id g g from tendsto_id) hL,
    Gate.degree p d i k hw ht hL,Gate.clipped p d i k (M+8) hw ht,hf,ha]
    with s hp hu hLw hx hv₀ hv₁ hr₀ hr₁ hreg he hprice hpay hg₀ hg₁ hc hf ha
  intro n hN hn hn' u hu' hmin hmax T hT hW f hf'
  obtain ⟨c,ha⟩ := ha
  obtain ⟨hx₁,hx₀⟩ := hLw.2 _ hx
  have h := hreg n hN u hmax T hT hW
  refine physical_compare p d hp hu hL hLw.1 hprice hpay i s (x s) (δ s+x s) hn hn' hu'
    subset_union_left hW f hf' (positive (p.hz _) hκ) (positive (p.hz _) hκ)
    (hv₁ _ hn' hW) (hv₀ _ hn hW) ?_ ?_ (he _ h _ hx) (hg₁ _ hx₁ u)
    (hg₀ _ hx₀ u) (hc _ (hx.trans hu) u) (hf u hmax) (ha u hmin hmax)
  · simpa only [layers,Depth.move,add_zero,Int.toNat_natCast] using hr₁ _ h _ hx₁
  simpa only [layers,Depth.move,add_zero,Int.toNat_natCast] using hr₀ _ h _ hx₀

end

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

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "d₀" => Selection.Layer.displacement D₀ (layers Z)
local notation "U₀" => C.words J a.R

local notation "p₀" => Exact.profile C
open Finset PowerSeries WordJet
open Actual.Ancestor.Insert (pair)
open Actual.Ancestor.Advance (panel_read)
open Posterior (crop)
open Meet.Reading (project)
open Actual.Ancestor.Shift.Scale (radius)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (Sparse next_time)
open Actual.Overlap.Interpolation (whole)
variable {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ (Modes V)}
    (d : Directions (Exact.profile C) B)
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable [l.NeBot] {A₀ : ℕ → ℝ} {T : ℕ → ℕ}
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (select_ball)
open Gate (budget Matched)

theorem all_scopes (hp : (Exact.profile C).Certified)
    (hn : (fun s => w (s+1)) =O[l] w) (ht : Meet.Weight.Room l w A₀ T)
    (hs : Magnetic.Word.Trace.Source l T V.K (layers Z) U₀)
    (hw : Sparse l w d₀ V.K U₀)
    (hm : ∀ k L, 2*(L+11)+12 ≤ k → Matched C k L) :
    Lag.Panel.Rebased l w id d d₀ := by
  refine rebased p₀ d fun b q N => ?_
  filter_upwards [eventually_ge_atTop (N+5),eventually_ge_atTop (2*(budget (N+8)+11)+12),
    similar C.axis.speed hw b (q*3+1) (N+6)] with k hk hk' he
  have h := Nat.le_succ_of_le hk'
  refine select_ball C.axis.speed.pos ?_
  intro x hx
  refine eventually_all.mpr fun i => scope p₀ d hn ht hs (visible a) hk i hx a.bound he
    (Gate.discard C a.bound q (N+8)) ?_
  exact Gate.projected C d hp a.bound hx (hm _ _ h) h q i

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel
end
