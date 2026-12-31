module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Charge

/-! The clipped lens can act as the fixed receiver for the full chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
open MeasureTheory Filter
open Latitude (widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Pencil (base top fee clip)

variable {G : Ground H} {a b d r B : ℝ}
open scoped Pointwise

variable {M : Set ℂ → VonNeumannAlgebra H} {A U E : Set ℂ}

theorem adjoin (w : Seamless M) (hE : IsOpen E) (hA : IsOpen A)
    (hb : Bornology.IsBounded E) (hi : A ⊆ E)
    (hm : Cell.Seam M (frontier A)) :
    M E = join (M A) (M (E \ closure A)) := by
  refine le_antisymm ?_ (join_le.mpr ⟨w.planar.isotone hi,w.planar.isotone sdiff_subset⟩)
  refine (hm.remove hE hb).le.trans ((w.planar.isotone ?_).trans
    (w.union_le hA (hE.sdiff isClosed_closure) (hb.subset hi) (hb.subset sdiff_subset)))
  intro z hz
  by_cases h : z ∈ A
  · exact .inl h
  exact .inr ⟨hz.1,fun ha => hz.2 ⟨ha,fun hh => h (interior_subset hh)⟩⟩

theorem reverse (v : Vacuum x) (w : Seamless M) (he : IsOpen E) (hu : IsOpen U)
    (hb : Bornology.IsBounded E) (hc : Bornology.IsBounded U)
    (hm : Cell.Seam M (frontier (E ∩ U))) :
    Slice.arm M x E U = chargeAt x (M (E ∩ U)) (M U) (M (E \ closure (E ∩ U))) := by
  have hf : U \ closure E = U \ closure (E ∩ U) := by
    ext z
    simp only [Set.mem_sdiff]
    refine and_congr_right fun hz => not_congr ⟨fun h => ?_,fun h =>
      closure_mono inter_subset_left h⟩
    rw [inter_comm]
    exact hu.inter_closure ⟨hz,h⟩
  rw [Slice.arm,hf,adjoin w he (he.inter hu) hb inter_subset_left hm,
    adjoin w hu (he.inter hu) hc inter_subset_right hm]
  refine Strong.Opening.flip v
    (w.planar.matrix _ (he.sdiff isClosed_closure) (hb.subset sdiff_subset))
    (w.planar.matrix _ (hu.sdiff isClosed_closure) (hc.subset sdiff_subset))
    (w.planar.locality ?_) (w.planar.locality ?_) (w.planar.locality ?_)
  · exact disjoint_left.mpr fun _ hz h => hz.2 (subset_closure h)
  · exact disjoint_left.mpr fun _ hz h => hz.2 (subset_closure ⟨hz.1,h.1⟩)
  exact disjoint_left.mpr fun _ hz h => h.2 (subset_closure hz)

theorem seam_expand {t : ℝ} (ht : 0 < t)
    (hf : Cell.Seam (placed M t) (frontier ((t⁻¹:ℝ) • A))) :
    Cell.Seam M (frontier A) := by
  refine ⟨isClosed_frontier,fun {E} he hb => ?_⟩
  have hg := hf.remove (he.smul₀ (inv_ne_zero ht.ne')) (hb.smul₀ t⁻¹)
  rw [frontier,closure_smul₀' (inv_ne_zero ht.ne'),interior_smul₀ (inv_ne_zero ht.ne'),
    ← smul_set_sdiff₀ (inv_ne_zero ht.ne'),← smul_set_sdiff₀ (inv_ne_zero ht.ne')] at hg
  change M (t • (t⁻¹ • E)) = M (t • (t⁻¹ • (E \ frontier A))) at hg
  rwa [smul_inv_smul₀ ht.ne',smul_inv_smul₀ ht.ne'] at hg

theorem canonical {θ C l : ℝ} {n : ℕ}
    (h : Pencil.Shape n C l a θ) (ha : 0 < a)
    (ht : θ ∈ Latitude.belt) (hr : r ∈ widths) (v : Vacuum x)
    (w : Seamless (planeNet G.net)) :
    let N := planeNet G.net
    Bornology.IsBounded (Pencil.left a r) ∧ Bornology.IsBounded (top a r) ∧
    Cell.Seam N (frontier (Pencil.base a r)) ∧ Approximable (N (clip a r)) ∧ Apart (N (top a r)) (N (clip a r)) ∧
      chargeAt x (N (Pencil.base a r)) (N (top a r)) (N (clip a r)) = fee G x a r := by
  have hz : (θ,r) ∈ Loop.patch := ⟨ht,hr⟩
  have ho := orbit_pos hz
  have hb : Bornology.IsBounded (Pencil.left a r) := by
    have hy := (isBounded_ball.subset (h.moves.small _ hr)).smul₀ (orbit (θ,r))
    rwa [Pencil.V,smul_inv_smul₀ ho.ne'] at hy
  have hc : Bornology.IsBounded (top a r) := by
    have hy := (isBounded_ball.subset (h.moves'.small _ hr)).smul₀ (orbit (θ,r))
    rwa [Pencil.V,smul_inv_smul₀ ho.ne'] at hy
  have hm : Cell.Seam (planeNet G.net) (frontier (Pencil.left a r ∩ top a r)) := by
    rw [Pencil.common]
    exact seam_expand ho (((h.first.motion.shape _ hr).1.covers ha).seam
      (w.placed ho) isClosed_frontier)
  have he : IsOpen (Pencil.left a r) := Pencil.cap_open _ _ _
  have hu := Pencil.top_open a r
  refine ⟨hb,hc,by rw [← Pencil.common]; exact hm,w.planar.matrix _ (he.sdiff isClosed_closure) (hb.subset sdiff_subset),
    w.planar.locality ?_,?_⟩
  · exact disjoint_left.mpr fun _ hz ht => ht.2 (subset_closure
      ((Pencil.common a r) ▸ (show _ ∈ Pencil.left a r ∩ top a r from ⟨ht.1,hz⟩)))
  have eq := reverse v w he hu hb hc hm
  rw [Pencil.common] at eq
  exact eq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
