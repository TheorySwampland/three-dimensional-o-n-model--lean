module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Journey
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Price
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Price a radial gate by the two original curvature bills.
A common shift through regular levels avoids the exceptional
scales in the deformation of the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Metric MeasureTheory Filter Biarc Loop.Time
open Strong.Opening (inset exterior Endpoints endpointSum)
open Strong.Hinge (zone Paid)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {M : Set ℂ → VonNeumannAlgebra H} {X : H}
    {f : Frame} {p : ℝ × ℝ} {w l b ε : ℝ} {β : ℝ → ℝ} {N U Z : Set ℂ}

local notation "𝓜" => planeNet G.net

structure Bill (X : H) (M : Set ℂ → VonNeumannAlgebra H) (l b : ℝ) (β : ℝ → ℝ) : Prop where
  integral : Integrable β
  nonneg : ∀ a, 0 ≤ β a
  charge : ∀ᵐ a : ℝ, a ∈ zone → Paid X M (l/2000) (10^10*b) a (β a)

theorem Label.selected (h : Room w l b) (hf : f.base = north) (hg : f.normal = triple 0 1 0)
    (hp : |p.1| ≤ 10 ∧ |p.2| ≤ 10) (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (k : Bill X 𝓜 l b β)
    (ha : Regular β (-p.1)) (hc : Regular β (-p.2))
    (L : ℝ≥0∞) (hl : ENNReal.ofReal (β (-p.1)+β (-p.2)) < L)
    (C : Set ℝ) (hC : C.Countable) :
    ∃ᶠ s in 𝓝[>] (0:ℝ), s ∉ C ∧ ∃ F Y : Bool → Set ℂ,
      Endpoints 𝓜 (shell f p w l) (cut w l b) b s F Y ∧
      endpointSum X 𝓜 (shell f p w l) (cut w l b) b s F Y ≤ L := by
  obtain ⟨R,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hl
  have hi := ha.at_depth hc k.integral k.charge (ENNReal.ofReal_lt_ofReal_iff'.mp h₁).1
    h.scale.1 C hC
  refine (hi.and_eventually (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 b from
    Ioo_mem_nhdsGT h.pos)).mono ?_
  rintro s ⟨⟨hs,hu,hv,hw⟩,ht⟩
  let g : Label f p w l b s := ⟨h,hf,hg,hp,ht.1,ht.2.le⟩
  have he (i : Bool) : -active p w s i = -bend p i + shift w s := by
    rw [active]
    ring
  have hy (i : Bool) : -active p w s i ∈ zone := by
    exact abs_le.mp (by rw [abs_neg]; exact g.bend_bound i)
  have hx (i : Bool) : Paid X 𝓜 (l/2000) (10^10*b) (-active p w s i) (β (-active p w s i)) := by
    have hh := hy i
    rw [he] at hh ⊢
    cases i
    · exact hu hh
    exact hv hh
  refine ⟨hs,g.frame,g.view,g.endpoints m hr,(g.cost hx).trans ?_⟩
  rw [← ENNReal.ofReal_add (k.nonneg _) (k.nonneg _),he,he]
  exact (ENNReal.ofReal_le_ofReal hw.le).trans h₂.le

theorem Room.gate [TopologicalSpace.SeparableSpace H]
    (h : Room w l b) (hf : f.base = north) (hg : f.normal = triple 0 1 0)
    (hp : |p.1| ≤ 10 ∧ |p.2| ≤ 10) (q : Lower.Source G τ V) (v : Vacuum X)
    (hr : Corner.Rotations G ξ) (hc : Corner.Circles G)
    (hε : 0 ≤ ε) (he : Strong.Estimates X 𝓜 48 b ε)
    (k : Bill X 𝓜 l b β) (ha : Regular β (-p.1)) (hc' : Regular β (-p.2))
    (hu : Pivot.Gate (inset (shell f p w l) 0) N U Z (cut w l b) b) :
    chargeAt X (𝓜 N) (𝓜 U) (𝓜 Z) ≤
      ENNReal.ofReal (3*ε) + ENNReal.ofReal (β (-p.1)+β (-p.2)) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hs := (shell_lip h.scale.1 f p l).continuous
  have hn : Seam 𝓜 (frontier (inset (shell f p w l) 0)) :=
    (h.shell_rim m hr hf hg p le_rfl).mono m
      (fun _ hz => (frontier_lt_subset_eq continuous_const hs hz).symm) isClosed_frontier
  exact hu.bound (h.chart hf hg hp m hr) hn q v
    (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) he (Strong.Chord.cyclic q hc)
    hε (Label.selected h hf hg hp m hr k ha hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
