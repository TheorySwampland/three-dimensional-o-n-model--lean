module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Pairing
import Mathlib.Tactic.Abel

/-! Use the exact discrete divergence to define the local dilation
flux. Subtracting two cutoffs leaves the trace on their intervening
annulus and a term involving only the divergence residual there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift)
open Rigid.Special.WallFilter.Lattice (pair)

def flux (n : ℕ) (f : Site → ℝ) (v : Fin 3 → Site → ℝ)
    (Y : Fin 3 → Observable) (A : Observable) : Observable :=
  -pair n f A - ∑ j, pair n (fun z => f z * v j z) (Y j)

def remainder (r : ℕ) (w : Site → ℝ) (v : Fin 3 → Site → ℝ) (Y : Fin 3 → Observable) :=
  ∑ j, layer r (fun z => w z * v j z) (Y j)

variable {m n r : ℕ} {f g : Site → ℝ}

theorem extend_pair (hf : ∀ z ∉ box m, f z = 0) (hm : m ≤ n) (X : Observable) :
    pair m f X = pair n f X := by
  unfold pair
  refine Finset.sum_subset (Critical.Cut.box_subset hm) (fun z _ hz => ?_)
  rw [hf z hz,zero_smul]

theorem pair_gap (hf : ∀ z ∉ box m, f z = 0) (hg : ∀ z ∉ box n, g z = 0)
    (hw : ∀ z ∉ annulus r, g z = f z) (X : Observable) :
    pair n g X - pair m f X = layer r (g-f) X := by
  let N := max m (max n (2048*r))
  have hm : m ≤ N := le_max_left ..
  have hn : n ≤ N := le_max_of_le_right (le_max_left ..)
  have hr : 2048*r ≤ N := le_max_of_le_right (le_max_right ..)
  have ht : annulus r ⊆ box N := Finset.sdiff_subset.trans (Critical.Cut.box_subset hr)
  rw [extend_pair hf hm,extend_pair hg hn]
  simp only [pair,layer,Pi.sub_apply,sub_smul,← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset ht fun z _ hz => ?_
  rw [hw z hz,sub_self]

theorem flux_gap (hf : ∀ z ∉ box m, f z = 0) (hg : ∀ z ∉ box n, g z = 0)
    (hw : ∀ z ∉ annulus r, g z = f z)
    (v : Fin 3 → Site → ℝ) (Y : Fin 3 → Observable) (A : Observable) :
    flux m f v Y A - flux n g v Y A = layer r (g-f) A + remainder r (g-f) v Y := by
  have he (j : Fin 3) : pair n (fun z => g z * v j z) (Y j) -
      pair m (fun z => f z * v j z) (Y j) = layer r (fun z => (g-f) z * v j z) (Y j) := by
    have hg' (z : Site) (hz : z ∉ box n) : g z * v j z = 0 := by rw [hg z hz,zero_mul]
    have hf' (z : Site) (hz : z ∉ box m) : f z * v j z = 0 := by rw [hf z hz,zero_mul]
    have hw' (z : Site) (hz : z ∉ annulus r) : g z * v j z = f z * v j z := by rw [hw z hz]
    rw [pair_gap (f := fun z => f z * v j z) (g := fun z => g z * v j z) hf' hg' hw' (Y j)]
    exact congrArg (fun w => layer r w (Y j)) (funext fun z => (sub_mul (g z) (f z) (v j z)).symm)
  have hu := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = _) (fun j _ => he j)
  rw [Finset.sum_sub_distrib] at hu
  rw [flux,flux,remainder,← hu,← pair_gap hf hg hw]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
end
