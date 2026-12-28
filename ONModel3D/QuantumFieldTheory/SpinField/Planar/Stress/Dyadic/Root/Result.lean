module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Standard

/-! The reverse exponent is chosen before the depth and the two
original-law error rates. Neither clipping nor insertion has to be
estimated in the free cube after changing the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Filter NonGaussian

namespace Nets

/-- At any sufficiently large pair of scales, two first moments of
clipping errors and one signed wall estimate for each colour suffice. -/
def Estimates (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (d : ℝ)
    (h : ℕ → ℝ) (A K a D q : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n → ∀ N : Nets, N.k = k → N.D = d →
    N.Scheduled h A n m → 6 * N.reach ≤ 2 * reportRadius h K A m →
    N.ClipSmall W ν false (Mesh.depth A (h n)) a D q (Mesh.depth A (h m)) ∧
    N.ClipSmall W ν true (Mesh.depth A (h m)) a D q (Mesh.depth A (h m)) ∧
    N.WallSmall W ν (2 * reportRadius h K A m) a D q (Mesh.depth A (h m))

def price (k : ℕ) (W : Grid.Window) (D : ℝ) : ℝ :=
  projectionFactor * coefficient k (comparisonPrice k W D)

theorem price_pos {k : ℕ} (hk : 4 ≤ (k : ℝ)) (W : Grid.Window) (D : ℝ) :
    0 < price k W D := by
  have h : 0 < k := by exact_mod_cast (by linarith : 0 < (k:ℝ))
  exact mul_pos projectionFactor_pos (coefficient_pos h (comparisonPrice_pos W k D).le)

theorem rootBound {ν : Grid.Law} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) :
    ∃ γ c : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧
      ∀ {α κ : ℝ}, Parameters α κ → ∀ {k : ℕ} (hk : 4 ≤ (k : ℝ)) (d : ℝ),
      ∀ {A K a D q : ℝ}, 0 < A → 2040 ≤ K → 0 < a → 0 ≤ D →
      Estimates ν (Grid.Window.standard k hk) k d (reportScale α κ) A K a D q →
      RootBound ν (Grid.gaussian ν k hk d) (reportScale α κ) A K γ (Heat.rate γ c a)
        (price k (Grid.Window.standard k hk) D) (comparisonPower q) := by
  obtain ⟨γ,c,C,hγ,hγ',hc,_,hwin⟩ := critical_window hν ht
  refine ⟨γ,c,hγ,hγ',hc,?_⟩
  intro α κ hpair k hk d A K a D q hA hK ha hD herr
  let W := Grid.Window.standard k hk
  let h := reportScale α κ
  have hK' : 0 < K := by linarith
  have hw := hwin hpair hA hK' ha (comparisonPrice k W D) (comparisonPower q)
  have hlen : ∀ᶠ n : ℕ in atTop, 4 * (k:ℝ) ≤ Mesh.length h n :=
    hpair.length.eventually_ge_atTop _
  filter_upwards [hw,herr,eventually_forall_ge_atTop.mpr hlen] with n hn he hl m hm hm' p
  obtain ⟨hadj,hr,_,hp,hweight⟩ := hn m hm hm'
  obtain ⟨N,hk',hd,hs⟩ := scheduled_exists k hk d hadj hA.le (hl n le_rfl) (hl m hm)
  have hroom := hs.room hA.le hK
  obtain ⟨hx,hy,hz⟩ := he m hm hm' N hk' hd hs hroom
  have hr' : 2 * N.reach ≤ 2 * reportRadius (reportScale α κ) K A m := by omega
  have hev : Function.Even W.value := Grid.Window.standard_even k hk
  have hh := N.comparison W hν p hs hA.le hr hr' hD hev hp
    (by rw [hk']; exact hweight) hx hy hz
  simpa only [price,reading,hk',hd,W,Grid.gaussian] using hh

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
