module

public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Orient

/-! The two different half times give a single periodic prism at their arithmetic mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture

open MeasureTheory Filter Real
open Shape (coefficient theta d B widths)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {r R M : ℕ} {ρ β A : ℝ}

open Character (haar)
open Restriction (H)
open Affinity (U half)
open Periodic (T)
variable {n : ℕ} [NeZero n]

theorem half_add (hL : Even L.val) (hM : r+R = 2*M) :
    M*L.val = half L r + half L R := by
  have h : 2*(M*L.val) = 2 * half L r + 2 * half L R := by
    rw [Affinity.twice hL, Affinity.twice hL, ← add_mul, hM, mul_assoc]
  omega

theorem product (hβ : 0 ≤ β) (hL : Even L.val)
    (hr : 0 < r) (hM : r+R = 2*M) (z : Layer N L × Layer N L) :
    U N L β r z * U N L β R z =
      flux N L β r R M * Periodic.stationaryDensity β (half L r) (half L R) z := by
  obtain ⟨s,t⟩ := z
  rw [Affinity.U_apply, Affinity.U_apply, Periodic.stationaryDensity,
    ← half_add hL hM, flux, div_mul_div_comm, div_mul_div_comm]
  have h := Shape.theta_pos N hβ hL (middle_pos hr hM)
  change _ = theta N L β M * _ / (_ * theta N L β M)
  rw [mul_comm _ (theta N L β M), mul_div_mul_left _ _ h.ne']

def sample (r : ℕ) (p : (T n L → Spin N) × H N) :=
  orient (Periodic.read (half L r) p.1, p.2)

abbrev prism (N L : ℕ+) (β : ℝ) (n : ℕ) [NeZero n] :=
  (Periodic.law N L β n).prod (haar (H N))

theorem integral_read (hβ : 0 ≤ β) (hL : Even L.val)
    (hr : 0 < r) (hR : 0 < R) (hM : r + R = 2*M) (hn : n = M*L.val)
    {F : Layer N L × Layer N L → ℝ} (hF : Measurable F) :
    (∫ z, F z * (U N L β r z * U N L β R z) ∂Facing.reference N L β) =
      flux N L β r R M * ∫ p, F (sample r p) ∂prism N L β n := by
  have hm := Affinity.half_pos hL hr
  have hk := Affinity.half_pos hL hR
  have hd := (Periodic.continuous_stationaryDensity N L β (half L r) (half L R)).measurable
  have hp := (Periodic.stationary N L hβ hm hk (hn.trans (half_add hL hM))).prod
    (MeasurePreserving.id (haar (H N)))
  rw [prod_withDensity_left hd.ennreal_ofReal] at hp
  have hi := Periodic.test_density hp (hd.comp measurable_fst)
    (fun z => (Periodic.stationaryDensity_pos hβ hm hk z.1).le)
    (hF.comp (preserving N L β).measurable)
  rw [integrate β r R hF]
  have he : (∫ p, F (sample r p) ∂prism N L β n) =
      ∫ z, F (orient z) * Periodic.stationaryDensity β (half L r) (half L R) z.1
        ∂(Facing.independent N L β).prod (haar (H N)) := hi
  rw [he, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [product hβ hL hr hM, mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture
end
