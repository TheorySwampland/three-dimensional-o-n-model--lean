module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Observe
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convergence at arbitrary starts gives both moving kernels
and all the lagged tests at each translated center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed)
open Recursion (Moving Rigid Visible Detects residual)
open Couple (solve total)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I]
    {σ : Type*} {F : Filter σ} {K : σ → ℕ} {q : σ → ℕ → Letters A}
    {H : ∀ s, History I (q s)} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    {h : ∀ s j S x, 0 < entries (q s j) S x} {hh : ∀ s j, Homogeneous (q s j)}
    {V : σ → ℕ → ∀ l, Word A l → ℝ} {k : ℕ} {d D P r c C γ κ : ℝ} {y B : σ → ℝ}


variable {p : Letters A} {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p}

structure Trends (F : Filter σ) (K : σ → ℕ) (H : ∀ s, History I (q s))
    (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ) (L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p) : Prop where
  growing : Tendsto K F atTop
  matrices : Approaches F K (fun s => (H s).M) M₀
  words : ∀ l, Words (positions F K) (fun a => q a.1 (a.2+l)) p
  follows : ∀ l x, Follows (positions F K) (fun a => q a.1 (a.2+l+1)) p
      (fun a => (H a.1).L a.2 (a.2+l+1) (Pi.single x 1)) (L₀ l (Pi.single x 1))

theorem Trends.center (u : Trends F K H M₀ L₀) {W : σ → ℕ} (hw : Tendsto W F atTop)
    (hW : ∀ᶠ s in F, 2*W s ≤ 3*K s) :
    (∀ j, Words F (fun s => q s (W s+j)) p) ∧
    ∀ j l x, Follows F (fun s => q s (W s+j)) p
      (fun s => (H s).L (W s+j-1-l) (W s+j) (Pi.single x 1)) (L₀ l (Pi.single x 1)) := by
  constructor
  · intro j S x
    exact (u.words j S x).comp (position_map (f := id) (i := W) tendsto_id
      (hW.mono fun s hs => by change W s ≤ 2*K s; omega))
  intro j l x ε hε
  let i (s) := W s+j-1-l
  have hi : Tendsto (fun s => (s,i s)) F (positions F K) := by
    refine position_map (f := id) (i := i) tendsto_id ?_
    filter_upwards [hW,u.growing.eventually (eventually_ge_atTop (2*j))] with s hs h'
    change W s+j-1-l ≤ 2*K s
    omega
  obtain ⟨S,f,g,hf,hb,hg⟩ := u.follows l x ε hε
  refine ⟨S,fun s => f (s,i s),g,fun x => (hf x).comp hi,?_,hg⟩
  filter_upwards [hi.eventually hb,hw.eventually (eventually_ge_atTop (l+1))] with s hs h'
  change ‖(H s).L (i s) (i s+l+1) (Pi.single x 1) -
    (Hilbert.tests (q s (i s+l+1))).expand S (f (s,i s))‖ ≤ ε at hs
  rw [show i s+l+1 = W s+j by unfold i; omega] at hs
  exact hs

theorem columns (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc : c ≤ -log r) (hD : 0 < D)
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s)) :
    ∀ᶠ s in F, ∀ j ≤ 3*K s, ∀ i < j, ∀ x, Decays (q s j) (2*k) d
      (D*exp (-(c*((j:ℝ)-i)))) (canon (h s j) ((H s).L i j (Pi.single x 1))) := by
  filter_upwards [e] with s hs j hj i hi x
  exact (hs.layer j (by omega) i hi x).mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_left (rate_step hr.1 hc hi.le) hD.le)

private theorem enlarge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : σ → ℤ → ℕ → (I → ℝ) →L[ℝ] E} {O₀ : ℕ → (I → ℝ) →L[ℝ] E}
    (h : Moving F K O O₀ c C) (hC : C ≤ D) : Moving F K O O₀ c D := by
  refine ⟨h.growing,h.limit,?_⟩
  filter_upwards [h.bound] with s hs j hj l
  exact (hs j hj l).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)

theorem Trends.moving [F.NeBot] (u : Trends F K H M₀ L₀)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hc : c ≤ -log r) (hc' : 0 ≤ c)
    (hd : 0 < d) (hD : 0 < D) (hk : 1 ≤ k) (hκ : 0 < κ)
    (hq : ∀ s j, Lower (q s j) κ) (hp : Lower p κ)
    (h₀ : ∀ S x, 0 < entries p S x) (hh₀ : Homogeneous p) (hh : ∀ s j, Homogeneous (q s j))
    (e : ∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s)) (J : Finset (Probe.Index A)) :
    let O₀ := fun l => panelAt J h₀ hh₀ (L₀ l)
    ∃ Z > (0:ℝ), Moving F K (matrix H K M₀) M₀ c Z ∧
      Moving F K (observation J O₀ H K h hh) O₀ c Z := by
  intro O₀
  have hm : Moving F K (matrix H K M₀) M₀ c D := by
    refine u.matrices.moving u.growing hc' hD.le ?_
    filter_upwards [e] with s hs j hj i hi x
    exact (hs.kernel j (by omega) i hi x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rate_step hr.1 hc hi.le) hD.le) (norm_nonneg _))
  obtain ⟨Z,hZ,hz⟩ := panel_moving J (q := p) (F := F) (K := K) (p := q) (I := I)
    (L := fun s => (H s).L) (L₀ := L₀) hκ hd
  have ho : Moving F K (observation J O₀ H K h hh) O₀ c (Z*D) := by
    refine hz h h₀ hh hh₀ hD.le hc' hq hp u.growing (fun l => ?_) u.follows ?_
    · exact fun S x => by
        simpa only [← Nat.add_assoc] using u.words (l+1) S x
    filter_upwards [columns hr hc hD e] with s hs j hj i hi x
    exact (hs j hj i hi x).mono (by omega) le_rfl le_rfl
  exact ⟨max D (Z*D),hD.trans_le (le_max_left _ _),enlarge hm (le_max_left _ _),
    enlarge ho (le_max_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
