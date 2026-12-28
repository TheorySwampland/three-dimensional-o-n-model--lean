module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Angular

/-! Both grid spacings meet the order and radius hypotheses of one
rotation schedule, using the plane estimate at its original threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Filter Chain.Report

namespace Nets

variable {α κ A : ℝ} {k : ℕ} {ν : Grid.Law}

def Planes (ν : Grid.Law) (α : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ R ≥ Real.exp (N ^ 200),
    ∀ m : ℕ, (m : ℝ) ≤ 2 * N ^ α → Rotation.PlaneBound ν R N m

theorem schedule (W : Grid.Window) (hp : Parameters α κ) (hk : 4 ≤ (k : ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Planes ν α) :
    ∀ᶠ m : ℕ in atTop, ∀ R ≥ Mesh.length (reportScale α κ) m / 2,
      Schedule ν W k R (angular m) (reportSize α m) := by
  obtain ⟨b,hb⟩ := hc
  have ht : Tendsto (fun n => (reportSize α n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_size hp.alpha)
  filter_upwards [angular_tendsto.eventually hr,angular_tendsto.eventually_ge_atTop b,
    outerSize_tendsto.eventually_ge_atTop 1,ht.eventually_ge_atTop 2,
    ht.eventually_ge_atTop (floorCost W k),angular_mesh hp,
    mesh_large hp.alpha hp.alpha_le hp.kappa_lt.le,
    hp.length.eventually_ge_atTop (2*b)] with m hplane hang hsize h₂ hcost hmesh hwide hlen R hR
  have hR' : b ≤ R := by
    change 2*b ≤ Mesh.length (reportScale α κ) m at hlen
    linarith
  have hsmall : Real.exp (2 * angular m ^ 5) ≤ R := by
    refine le_trans ?_ (hwide.trans hR)
    have h₀ := zero_le_one.trans hsize
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold angular; positivity)
        (by unfold angular; linarith : angular m ≤ outerSize m) 5) zero_le_two)
  refine ⟨hb R hR' _ hang,hsmall,hk,hcost,order_half hp hsize h₂,
    hplane R (hmesh.trans hR) _ ?_⟩
  rw [Nat.cast_pow]
  exact order_angular hp hsize

theorem paired_schedule (W : Grid.Window) (hp : Parameters α κ) (hk : 4 ≤ (k : ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Planes ν α) :
    ∀ᶠ m : ℕ in atTop, ∀ N : Nets, N.k = k → ∀ n : ℕ,
      N.Scheduled (reportScale α κ) A n m → ∀ b,
      Schedule ν W N.k (N.length b) (angular m) (reportSize α m) := by
  filter_upwards [schedule W hp hk hc hr] with m hm N hk' n hs b
  rw [hk']
  apply hm
  rw [ge_iff_le,← hs.fine,div_le_iff₀ zero_lt_two,mul_comm]
  exact hs.comparable true b

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
