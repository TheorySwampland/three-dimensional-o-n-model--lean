module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Single

/-! Both wall cuts and the restoration price in the same local
entropy table, with the terminal and all old answers fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open UniqueCFT.Entropy
open Magnetic (Entry Inside old labels localH)
open scoped Real

variable {F B G T H : Finset Entry} {Q : Finset Site} {j : Tag} {E : Set Sample} {a C b : ℝ}

theorem Comparison.localize (s : Comparison (Magnetic.H ν X) T H F B G a b)
    (ht : Inside U T) (hh : Inside U H) (hf : Inside U F) (hb : Inside U B) (hg : Inside U G) :
    Comparison (localH ν X U) T H F B G a b := by
  rw [Comparison, Magnetic.local_cmi ν X ht hh hf, Magnetic.local_cmi ν X ht hh hb,
    Magnetic.local_cmi ν X ht hh hg]
  exact s

theorem Comparison.weaken {ι : Type*} [DecidableEq ι] {f : Finset ι → ℝ}
    {p d x y z : Finset ι} {e : ℝ} (s : Comparison f p d x y z a b) (h : b ≤ e) :
    Comparison f p d x y z a e :=
  le_trans s (add_le_add_right h _)

namespace Frame

variable (s : Frame ν U P L Z D A) (w : Screen U P Z A) (r : Screen U P Q A)
include s

/-- Substitute at the outer wall, descend from the intermediate wall
to the current observation, then restore the omitted Gaussian rows.
The estimate is on the local entropy table used in the stopping plan. -/
theorem resume (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hf : Inside r.V F)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p)
    {d : ℝ} (hcost : Integrable (s.overhead E X) (Magnetic.law ν X A) ∧
      (∫ p, s.overhead E X p ∂Magnetic.law ν X A) ≤ d)
    (Y : Panel)
    (hy : cmi (localH ν X U) (Magnetic.old (truth P))
      (labels (White.labels L D) A ∪ F) (Magnetic.old Y.read) ≤ b) :
    Comparison (localH ν X U) (Magnetic.old (truth P))
      (labels (White.labels L D) A ∪ Magnetic.old Y.read)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      (d + b) := by
  have hd : Disjoint P Q := (subset_sdiff.mp hq).2.symm.mono_left subset_union_right
  have ht := s.compare w e ha hb hq hi hj hn hg hcost
  have hu := r.inside s.region s.history s.target s.before.white hd hf ht
  have hm : Inside U (Magnetic.fresh {j}) :=
    Magnetic.inside_fresh.mpr fun k hk => by rw [mem_singleton.mp hk]; exact hj.trans w.cover
  have hv := hu.localize (Magnetic.inside_truth.mpr s.target)
    (Magnetic.inside_record s.history s.before.white s.before.trial)
    (fun i hi' => (hf i hi').trans r.cover) hm (Magnetic.inside_truth.mpr w.wall)
  exact (hv.restore (Magnetic.submodular s.before.window X)
    (Magnetic.old_disjoint (truth_read P Y)) ha hb).weaken (add_le_add_right hy _)

end Frame

namespace Setting

variable (s : Setting ν U J P W L Z D A) (w : Screen U P Z A) (r : Screen U P Q A)
include s

theorem resume (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hf : Inside r.V F)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p)
    (hc : 0 ≤ C) (h : ∀ M : Set Channel.Field,
      (∫ σ in M, max (increment ν J P W σ) 0 ∂ν.toMeasure) ≤ C * √(ν.toMeasure.real M))
    (he : (Magnetic.law ν X A).real E ≤ 1/25)
    (Y : Panel)
    (hy : cmi (localH ν X U) (Magnetic.old (truth P))
      (labels (White.labels L D) A ∪ F) (Magnetic.old Y.read) ≤ b) :
    Comparison (localH ν X U) (Magnetic.old (truth P))
      (labels (White.labels L D) A ∪ Magnetic.old Y.read)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      ((C + 3) * √((Magnetic.law ν X A).real E) + b) :=
  s.frame.resume w r e ha hb hq hi hj hn hf hg (s.charge_small e X hc h he) Y hy

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
