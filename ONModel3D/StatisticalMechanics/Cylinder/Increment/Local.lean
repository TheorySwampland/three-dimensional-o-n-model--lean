module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Prism

/-! First take infinite time at fixed width, then increase the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

open PhaseDiagram
open FixedCenter.Large (prismMap)
variable {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem iterated {g : ℕ+ × ℕ+ → ℝ} {f : ℕ+ → ℝ} {x : ℝ}
    (hg : Tendsto g atTop (𝓝 x))
    (hf : ∀ L, Tendsto (fun n => g (L,n)) atTop (𝓝 (f L))) :
    Tendsto f widths (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p,hp⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hg _ (half_pos hε))
  filter_upwards [(eventually_ge_atTop p.1).filter_mono Shape.widths_le] with L hL
  refine lt_of_le_of_lt (le_of_tendsto ((hf L).dist tendsto_const_nhds) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop p.2] with n hn
  exact (hp (L,n) ⟨hL,hn⟩).le

theorem prism_point (N L n : ℕ+) (β : ℝ) (m : ℕ) (u v : ℤ) :
    spinTwoPoint (torusState N β (prism (L,n))) (site m u v) =
      ∫ σ, ⟪(Periodic.slice 0 σ 0).val,
        (Periodic.slice (m : ZMod n.val) σ ![u,v]).val⟫_ℝ ∂Periodic.law N L β n.val := by
  refine (integral_periodLaw (prism (L,n)) _ (continuous_spin_inner N 0 (site m u v))).trans ?_
  refine integral_congr_ae <| ae_of_all _ fun σ => ?_
  simp [extendPeriod,prism,prismMap,site,Periodic.slice]

theorem corr_wide (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsErgodicGibbsState β ν)
    (u v : ℤ) (m : ℕ) :
    Tendsto (fun L => corr N L β ![u,v] m) widths (𝓝 (spinTwoPoint ν (site m u v))) := by
  refine iterated (prism_limit hN hβ hν (site m u v)) fun L => ?_
  refine (corr_limit N L hβ.le ![u,v] m).congr fun n => ?_
  exact (prism_point N L n β m u v).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
