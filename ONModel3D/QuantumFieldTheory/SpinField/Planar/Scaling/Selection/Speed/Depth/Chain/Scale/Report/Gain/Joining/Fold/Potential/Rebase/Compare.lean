module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Align
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Align the sampled potentials and their actual derivatives on a common interval, then recover the original local representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase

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
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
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

variable {x : ℕ → X} {ξ : X} {n k : ℕ} {B B' : ℝ} {ρ : Time → Time}
    {Y V : Fields X p.q} {T : Laws A X S} {z : Time → Letters A}
    {hh : ∀ i, Homogeneous (z i)}

open Actual.Overlap.Neighbor (reset)
open Actual.Update (Layers)
open Adjacent (blend blend_sum)
open Exact (Local Normal Evolves)

section

def vary (x : ℕ → X) (y : ℕ → ℝ) (ξ : X) (n : ℕ) (i : Fin (n+1)) (s : ℕ) :=
  x s + y s^8 • (node n i • ξ)

theorem vary_reset (hy : PositiveScale l y) (x : ℕ → X) (ξ : X) (i : Fin (n+1)) :
    ∀ᶠ s in l, reset y (vary x y ξ n i) s = reset y x s + node n i • ξ := by
  filter_upwards [hy.pos] with s hs
  rw [reset,vary,smul_add,inv_smul_smul₀ (pow_pos hs _).ne']
  rfl

theorem vary_unit (hy : PositiveScale l y) (hx : ∀ᶠ s in l, ‖reset y x s‖ ≤ 1/2)
    (hξ : ‖ξ‖ ≤ 1) (i : Fin (n+1)) :
    ∀ᶠ s in l, ‖reset y (vary x y ξ n i) s‖ ≤ 1 := by
  filter_upwards [hx,vary_reset hy x ξ i] with s hx hs
  rw [hs]
  exact Adjacent.inside hx hξ (mem_range.mpr i.isLt)

theorem vary_small (hy : PositiveScale l y) (hx : ∀ᶠ s in l, ‖reset y x s‖ ≤ 1/2)
    (hξ : ‖ξ‖ ≤ 1) (i : Fin (n+1)) :
    ∀ᶠ s in l, ‖vary x y ξ n i s‖ ≤ y s^8 := by
  filter_upwards [vary_unit hy hx hξ i,hy.pos] with s hu hs
  rw [reset,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pow_pos hs _)).le,
    inv_mul_le_iff₀ (pow_pos hs _),mul_one] at hu
  exact hu

def sample (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (ξ : X) (n : ℕ) (i : Fin (n+1)) :=
  Placement.field hκ p.lower p.Y p.R j y (reset y (vary x y ξ n i)) n

def signal (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n : ℕ) :=
  Placement.field hκ p.lower p.Y p.R j y (reset y x) n

def mark (V : Fields X p.q) (j : ℕ → ℕ) (x : ℕ → X) (y : ℕ → ℝ) (n : ℕ) :=
  Placement.field hκ p.lower V p.R j y (reset y x) n

variable (h : Position l g y p.R j z p.q (reset y x))
include h

theorem sample_local (hx : ∀ᶠ s in l, ‖reset y x s‖ ≤ 1/2)
    (hξ : ‖ξ‖ ≤ 1) (i : Fin (n+1)) : Local l y z 7 (sample p j x y ξ n i) := by
  have h' : Position l g y p.R j z p.q (reset y (vary x y ξ n i)) :=
    ⟨h.scale,h.tends,h.room,vary_unit h.scale hx hξ i,h.letters⟩
  exact Adjacent.placed h' (fun a => (p.series.stage a).tame p.series.built) n

theorem signal_local (n : ℕ) : Local l y z 7 (signal p j x y n) :=
  Adjacent.placed h (fun a => (p.series.stage a).tame p.series.built) n

end

section

variable (h : Position l g y p.R j z p.q (reset y x))
    (b : Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous D p.W.sites
      p.geometry.floor ξ p.Y p.F V T)

include h

set_option maxHeartbeats 1800000 in
theorem derivative_sum (hx : ∀ᶠ s in l, ‖reset y x s‖ ≤ 1/2)
    (hξ : ‖ξ‖ ≤ 1) (n : ℕ) (hB : 0 < B) :
    ∀ᶠ s in slice l y B,
      summed (z s) (blend (weights n) (sample p j x y ξ n) s) =
        evaluate (Adjacent.direction (Adjacent.read p j p.Y id z s) ξ)
          (reset y x s.1) n (y s.1) := by
  have he : ∀ᶠ s in slice l y B, Perturb.state p j s = z s :=
    (h.letters B hB).mono fun _ h => h.symm
  have hf := Adjacent.forms (n := n) p (ρ := id) he
  have hv (i : Fin (n+1)) := Adjacent.sum p (ρ := id) tendsto_id he (fun _ => rfl)
    h.tends h.scale h.room (vary_unit h.scale hx hξ i) (Polynomial.Series.field_converges p.series) n
  have hw := blend_sum (sample_local p h hx hξ) hB (weights n)
  filter_upwards [hf,eventually_all.mpr hv,hw,
    (time_limit l y B).eventually (eventually_all.mpr (vary_reset h.scale x ξ (n := n)))]
    with s hf hv hw hr
  rw [hw,← slope hf _ _ s.1]
  refine sum_congr rfl fun i _ => congrArg (weights n i s.1 • ·) ?_
  exact (hv i).trans (by rw [hr i])

include b in
set_option maxHeartbeats 1800000 in
theorem derivative [l.NeBot] [FiniteDimensional ℝ X]
    (hx : ∀ᶠ s in l, ‖reset y x s‖ ≤ 1/2)
    (hξ : ‖ξ‖ ≤ 1) (n k : ℕ) (hh : ∀ s, Homogeneous (z s)) :
    Trace l y hh k (blend (weights n) (sample p j x y ξ n)) (mark p V j x y n) := by
  intro B hB
  have he : ∀ᶠ s in slice l y B, Perturb.state p j s = z s :=
    (h.letters B hB).mono fun _ h => h.symm
  have hc := Adjacent.column p (ρ := id) (hh := hh) tendsto_id he (fun _ => rfl) b
    h.tends h.scale h.room h.small hξ hB k n
  have hv := Adjacent.sum p (ρ := id) tendsto_id he (fun _ => rfl) h.tends h.scale h.room
    h.small (Perturb.field_converges b) n
  refine hc.congr ?_
  filter_upwards [derivative_sum p h hx hξ n hB,hv] with s hu hv
  exact congrArg₂ (· - ·) hu.symm hv.symm

end

section

open Actual.Inset (RouteTo)
open Actual.Residual (on_slice)
open Exact (square positive_square)
variable {j' : ℕ → ℕ} {r' : ℕ → X} {z' : Time → Letters A}

set_option maxHeartbeats 1600000 in
theorem route (hp : p.Certified) (h : Position l g y p.R j z p.q x)
    (h' : Position l g y p.R j' z' p.q r') :
    RouteTo p.ν v.interior κ p.ε (Exact.level p.state) g Z l (square y) z
      (fun s => min (S (j s)) (S (j' s))) := by
  refine ⟨p.hz,p.hh,fun T => ?_⟩
  let t := depth (square y) T
  have hy := positive_square h.scale
  have ht := Geometry.inner_depth (R := p.R ∘ j) hy
    ((Exact.short h.scale).trans_isLittleO h.room) T
  have ht' := Geometry.inner_depth (R := p.R ∘ j') hy
    ((Exact.short h.scale).trans_isLittleO h'.room) T
  have hu : ∀ᶠ s in l, t s ≤ p.R (j s) :=
    ht.mono fun _ hs => by simp only [Function.comp_apply] at hs;unfold t;omega
  let B := 3*((T:ℝ)+1)+1
  have hB : 0 < B := by unfold B; positivity
  have hm := on_slice.mp ((h.letters _ (mul_pos two_pos hB)).filter_mono
    (Exact.outside h.scale hB))
  refine ⟨Geometry.inset p.a p.R j t,hp.2.inset_spans h.tends hu,
    hp.2.inset_windows h.tends hu,?_⟩
  filter_upwards [hu,ht',h.tends.eventually hp.2.large,h'.tends.eventually hp.2.large,
    hm,hy.upper_depth T,hy.large] with s hs ht h₁ h₂ hm hv hl
  simp only [Function.comp_apply] at ht
  constructor
  · rw [Nat.cast_min,← min_add_add_left]
    apply le_min
    · exact (Real.exp_le_exp.mpr (by exact_mod_cast
        (show t s ≤ 2*p.R (j s) by omega))).trans h₁.2.2
    · exact (Real.exp_le_exp.mpr (by exact_mod_cast
        (show t s ≤ 2*p.R (j' s) by unfold t;omega))).trans h₂.2.2
  intro i hi
  change i ≤ 3*t s+1 at hi
  have hc : (((i:ℤ)-t s).natAbs:ℝ) ≤ B*window (square y) s := by
    have hw : ((i:ℤ)-t s).natAbs ≤ 3*t s+1 := by omega
    refine (Nat.cast_le.mpr hw).trans ?_
    push_cast
    unfold B t
    linarith only [hl,hv]
  refine (hm _ hc).trans ?_
  change Z (p.a (j s)+(((p.R (j s):ℤ)+(i-t s:ℤ)).toNat+1)) =
    Z (p.a (j s)+(p.R (j s)-t s)+(i+1))
  exact congrArg Z (by omega)

end

section

open Actual.Overlap
open Exact (Paired)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable {j' : ℕ → ℕ} {x' : ℕ → X} {z' : Time → Letters A}
    {hz : ∀ s, Lower (z s) κ} {hz' : ∀ s, Lower (z' s) κ}
    {hh' : ∀ s, Homogeneous (z' s)}
    {A₀ : Time → Layers A} {a : ℕ}

local notation "S₀" => (fun s => min (S (j s)) (S (j' s)))
local notation "M₁" => mark p V j x y n
local notation "M₂" => mark p V j' x' y n
local notation "P₁" => signal p j x y n
local notation "P₂" => signal p j' x' y n

variable (h : Position l g y p.R j z p.q (reset y x))
    (h' : Position l g y p.R j' z' p.q (reset y x'))
    (b : Column g p.R v.U.letter v.interior hκ p.lower p.homogeneous D p.W.sites
      p.geometry.floor ξ p.Y p.F V T)

omit [Nonempty A] in
theorem identical (hy : PositiveScale l y) (hh : ∀ s, Homogeneous (z s))
    (k : ℕ) (U : Time → Layers A) : Paired l y hh k U U := by
  intro i hi B hB
  have hv := scale_slice hy B
  have ht : Adjacent.Error (slice l y B) (fun s : Time => y s.1) hh (k+1) (fun _ => 0) :=
    (Perturb.Pick.Price.zero hv hh (fun _ => 0) (k+1)).2
  simpa only [sub_self] using ht.estimate hv (Nat.lt_succ_self k) i hi

include h h' b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem compare [FiniteDimensional ℝ X] [l.NeBot]
    (hp : p.Certified) (hj : Setting p.ν p.δ v.interior v.U.letter l y z S₀)
    (hj' : Setting p.ν p.δ v.interior v.U.letter l y z' S₀)
    (hne : Near l y z' z)
    (hx : ∀ᶠ s in l, ‖reset y x s‖ ≤ 1/2) (hx' : ∀ᶠ s in l, ‖reset y x' s‖ ≤ 1/2)
    (hξ : ‖ξ‖ ≤ 1) (hn : k+12 < n)
    (hV : ∀ B > (0:ℝ), ∃ e > (0:ℝ), ∃ C, ∀ᶠ s in slice l y B, Decays (z s) 2 e C (A₀ s))
    (hM : ∀ i, Paired l y hh (k+6+1) (A₀+moved z' z (sample p j' x' y ξ n i))
      (sample p j x y ξ n i))
    (ha : Aligned v.interior hκ l y hz' hz n (k+6+4) P₂ P₁ M₂)
    (hh' : ∀ s, Homogeneous (z' s)) :
    Local l y z k (fixed hκ hz (moved z' z M₂) - M₁) := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hH := (signal_local p h n).lower h.scale (by decide : 6 ≤ 7)
  have hP := (signal_local p h' n).lower h.scale (by decide : 6 ≤ 7)
  have hU := Adjacent.placed h' b.tame n
  have hT := (Adjacent.placed h b.tame n).lower h.scale (by decide : 6 ≤ 7)
  have hu := Adjacent.canonical h' b hz' n
  have hv := Adjacent.canonical h b hz n
  have hf := Adjacent.forward_error h' p.series b p.physical p.shield p.steps hz' hh'
    (by omega : k+6+6 < n)
  have he := Adjacent.forward_error h p.series b p.physical p.shield p.steps hz hh
    (by omega : k+6 < n)
  have hn' := fixed_normal (hq := hz) hj hj' hU hu
  have hl := pair_difference h.scale hκ hz' hz hne hV
    (sample_local p h' hx' hξ) (sample_local p h hx hξ) hU
    (derivative p h' b hx' hξ n (k+6+1+4) hh') (derivative p h b hx hξ n (k+6+1) hh) hM
  exact Exact.comparison (hq := hz) p.state hp.1 p.W (route p hp h h') hj
    (Overlap.uniform p.state p.admits).stable p.physical p.shield
    (p.axis.lower _ p.axis.fixed) p.away p.positive
    (fun s => le_min (p.geometry.floor (j s)) (p.geometry.floor (j' s))) hH hH
    (fixed_local hz' h.scale hU) hT hn' hv
    (evolves hj hj' p.shield hH hP hU hne hu hh hf ha) he
    (identical h.scale hh (k+6) P₁) hl le_rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase
end
