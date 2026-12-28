module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Window

/-! The adjacent-pair comparison for the actual tensor network. The
only two inputs depending on the original law are the first moment of
the clipping change and the wall estimate for the signed insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {h : ℕ → ℝ} {A γ c C a D q : ℝ} {n m r : ℕ}

def reading (ν : Grid.Law) : Network :=
  Grid.Net.reading W ν (Grid.heights N.k N.D) N.k

theorem probe_eq (ν : Grid.Law) (h : ℕ → ℝ) (A : ℝ) (p : Part) (n : ℕ) (b : Bool)
    (hn : N.length b = Mesh.length h n) :
    probe (N.reading W ν) h A p n =
      project p (internalAverage (N.scalar W ν p b (Mesh.depth A (h n)))) := by
  rw [scalar,hn]
  exact Grid.tensor_contraction _ _

/-- The common exponent for the sixth moment and the cutoff bound. -/
def comparisonPower (q : ℝ) : ℝ := max 27 q

theorem comparison (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (hs : N.Scheduled h A n m) (hA : 0 ≤ A)
    (hr : 0 < r) (hr' : 2 * N.reach ≤ r) (hD : 0 ≤ D)
    (he : Function.Even W.value)
    (hp : ReverseAt ν r γ c C)
    (hw : Heat.Weights γ c C a (comparisonPrice N.k W D) (comparisonPower q)
      (Mesh.depth A (h m)))
    (hx : N.ClipSmall W ν false (Mesh.depth A (h n)) a D q (Mesh.depth A (h m)))
    (hy : N.ClipSmall W ν true (Mesh.depth A (h m)) a D q (Mesh.depth A (h m)))
    (hz : N.WallSmall W ν r a D q (Mesh.depth A (h m))) :
    let H := projectionFactor * coefficient N.k (comparisonPrice N.k W D)
    let M := Mesh.depth A (h m)
    let Y := probe (N.reading W ν) h A p m - probe (N.reading W ν) h A p n
    ∃ (E : Observable) (V : Site → Observable),
      Rerooted ν r Y E V
        (H * (Mesh.length h m)⁻¹ ^ 3 * Real.exp (-(Heat.rate γ c a * M ^ γ))) ∧
      RootMoments ν r V (H * (Mesh.length h m)⁻¹ ^ 3 * M ^ comparisonPower q) := by
  have hm := hs.one hA
  have hq : 27 ≤ comparisonPower q := le_max_left _ _
  have hq' : q ≤ comparisonPower q := le_max_right _ _
  have hclip : clipPrice N.k W ≤ comparisonPrice N.k W D :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hprice : projectionFactor * D ≤ comparisonPrice N.k W D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hq'' : 24 ≤ comparisonPower q := le_trans (by norm_num : (24:ℝ) ≤ 27) hq
  have hs' := hs.depth_upper hA
  have hr₀ : N.reach ≤ r := by omega
  have h₁ := Mesh.depth_one hA (hs.adjacent.fine.trans_le hs.adjacent.decrease) hs.adjacent.coarse
  have h₂ := (hs.adjacent.depth_le hA).trans (hs.depth_lower hA false)
  have hf := N.cutoff W hν p true hr₀ hm (hs.depth_lower hA true) (hs' true) hm
    hclip hq'' hprice (hy.mono hm hD le_rfl le_rfl hq' p)
  have hg := N.cutoff W hν p false hr₀ h₁ h₂ (hs' false) hm
    hclip hq'' hprice (hx.mono hm hD le_rfl le_rfl hq' p)
  rw [← N.probe_eq W ν h A p m true hs.fine] at hf
  rw [← N.probe_eq W ν h A p n false hs.coarse] at hg
  exact N.projected_pair W hν p hs hA hr hr' (comparisonPrice_pos W N.k D).le
    hp hw _ _ hf hg (fun b => N.palmEstimate W hν hs.comparable p b hr' hs' he hm
      (le_max_left _ _) hq (hz.mono hm hD le_rfl (price_le W N.k D) hq' p b))

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
