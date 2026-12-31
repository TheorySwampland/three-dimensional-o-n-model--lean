module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Solution

/-! All finite table estimates concern one and the same family of
columns. The conclusion uses a single limit for the moving laws,
the stationary recursion and its spatial bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Meet.Taylor (table)
open Tier (Slim lo)
open Recovery.Letter (Word)
open Joining.Transport (reading reading_bound expand_reading Near)
open Carrier.Contact (Words Follows)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : Trace.Strict p} {hq : Trace.Strict q}
    {V : Hilbert p} {W : Hilbert q} {k n N r i : ℕ} {c C d D e E b B ε δ : ℝ}

open Joining.Transport (column rate)
open Real (log)
open Tier (Symmetric Respects)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m M : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {L H : ℝ}

open Joining.Transport (target Accurate)
variable {u : ℕ → Letters A} {hu : ∀ i, Trace.Strict (u i)}
    {X : ∀ i, Hilbert (u i)} {G : ℕ → Hilbert q} {s : ℕ → ℕ} {α : ℝ}

open Spectrum (Base Band Admitted)
variable {x : Base β K q} {Z : Hilbert q} {a : ℕ} {f F : ℝ}

section

variable [Nonempty A]

structure Estimate (x : Base β K q) (hu : ∀ i, Trace.Strict (u i))
    (X : ∀ i, Hilbert (u i)) (Z : Hilbert q) (k M : ℕ) (b D H L d B f F E : ℝ) : Prop where
  symmetric : ∀ i, Symmetric β (u i)
  invariant : ∀ i, (symmetric i).projection x.respects (X i) = X i
  tables : ∀ i, Near (table (u i) (hu i) (box (Joining.Transport.radius D i)))
    (table q x.strict (box (Joining.Transport.radius D i))) (H*rate b M i)
  accurate : Accurate hu q b D X k L
  crude : ∀ i, Slim (hu i) k d (B*(b^3)^i) (X i)
  update : ∀ i, Slim x.strict (4*k) f (F*rate b 2 i)
    (Spectrum.error x Z (target hu q b D X) i)
  gradient : ∀ i, ‖x.root (Spectrum.delta (target hu q b D X) i)‖ ≤ E*rate b 2 i

structure Arrival (x : Base β K q) (hu : ∀ i, Trace.Strict (u i))
    (X : ∀ i, Hilbert (u i)) (Z : Hilbert q) (k : ℕ) (d D : ℝ) (W : Hilbert q) : Prop where
  admitted : Admitted x W
  fixed : W = x.step W + Z
  limit : Slim x.strict k d D W
  follows : Follows atTop u q X W
  actual : ∀ i, Slim (hu i) k d D (X i)

theorem combine (h : Spectrum.Solution x k c C Z G W)
    (hw : Follows atTop u q X W) (hx : ∀ i, Slim (hu i) k d D (X i)) :
    Arrival x hu X Z k (min c d) (max C D) W :=
  ⟨h.admitted,h.fixed,h.limit.mono (min_le_left _ _) (le_max_left _ _),hw,
    fun i => (hx i).mono (min_le_right _ _) (le_max_right _ _)⟩

end

/-! Choose constants before choosing the stationary and moving
letters. This allows the parameter of a trial to approach zero. -/

section

theorem passes (m a : ℕ) (hb : 1 < b) (hc : 0 < c) (hC : 0 < C)
    (hD : 0 < D) (hH : 0 ≤ H) (hd : 0 < d) (hB : 0 ≤ B) (hf : 0 < f)
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hk : 2 ≤ k) (hm : 32*k ≤ M) (L : ℝ) :
    ∃ α > (0:ℝ), ∃ P > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {u : ℕ → Letters A} {q : Letters A} {hu : ∀ i, Trace.Strict (u i)}
      {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A} {x : Spectrum.Base β K q}
      {X : ∀ i, Hilbert (u i)} {Z : Hilbert q},
      Band x k a c C →
      Estimate x hu X Z k M b D H L d B f F E →
      ∃ W, Arrival x hu X Z k α P W := by
  have hr := lt_min hf (mul_pos zero_lt_two (Real.log_pos hb))
  have hs : 0 < max F (max E (height (min f (2*log b)) D)) :=
    (height_pos _ _).trans_le (le_max_of_le_right (le_max_right _ _))
  have ht := growth_nonneg hb.le hr.le hD.le
  obtain ⟨r,hr',S,hS,hs'⟩ := Spectrum.solve m a hk hc hC hr hs ht
  obtain ⟨t,ht',T,hT,hg⟩ := recover hb hr' (mul_pos zero_lt_two hS) hD hH hd hB hk hm L
  refine ⟨min r t,lt_min hr' ht',max S T,hS.trans_le (le_max_left _ _),?_⟩
  intro A _ _ _ _ u q hu β K x X Z g h
  obtain ⟨W,hw⟩ := hs' g (sequence hb hk hf hD.le hF hE h.symmetric h.invariant
    h.update h.gradient)
  obtain ⟨hy,hx⟩ := hg h.tables h.accurate h.crude (hw.uniform (by omega) hr') hw.tends
  exact ⟨W,combine hw hy hx⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison
end
