module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply screening on the growing annulus, uniformly over every admissible
choice of the physical frame and both radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Stress.Fixed.Gap.Report (unit)
open Equator.Quiet.Profile.Shield (Screened)
open Source.Strong (outer_size price_unit site_floor screened_mono)

theorem Well.placement (h : Well s m) (hb : 0 < b) :
    ∃ (N : ℕ), ∃ C ≥ (1:ℝ), ∃ R₀ ≥ (1:ℝ),
    ∀ {r z} (F : Frame), F.ν = ν → F.ρ ∈ Ioc (0:ℝ) 1 → Band s z r F.t N →
    ∀ R ≥ R₀, ∀ A ≥ (1:ℝ), R*A ≤ exp (r.b_f*s.depth z.L z.R z.j) →
      ∀ B f, PositiveSource f B → (∀ y, ‖y‖ ≤ 6*R*A → b ≤ f y) →
        Placement F A R b C m f := by
  obtain ⟨K,hK,N₀,h₀⟩ := h
  obtain ⟨D,_,hd⟩ := price_unit hν
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2 (K*D/b))
  have hq' : 2 ≤ q := by
    exact_mod_cast (show (2:ℝ) ≤ q from (le_max_left _ _).trans hq.le)
  obtain ⟨C,hC,hc⟩ := h₀ q hq'
  have h₀ : (1:ℝ) ≤ 1024^2*(q:ℝ) := by
    exact_mod_cast (show 1 ≤ 1024^2*q by omega)
  refine ⟨N₀,max 1 C,le_max_left ..,1024^2*(q:ℝ),h₀,?_⟩
  intro r z F hF hρ ht R hR A hA hr B f hf hs
  have hm : 1024^2*q ≤ ⌈R⌉₊ := by exact_mod_cast (hR.trans (Nat.le_ceil R))
  have hv := h₀.trans hR
  let n := ⌈A*exp F.t⌉₊
  have he : exp F.t ≤ n := (le_mul_of_one_le_left (exp_pos _).le hA).trans (Nat.le_ceil _)
  have hn : N₀ ≤ n := Nat.cast_le.mp (ht.time.2.trans he)
  have hi : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₁ : A*exp F.t ≤ ((q*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hi)
  have hq₂ : ((⌈R⌉₊*n:ℕ):ℝ) ≤ 4*R*A*exp F.t := outer_size hv hA ht.time.1
  have hsmall : F.ρ + exp (-F.t) ≤ 2 := by
    linarith only [hρ.2,exp_le_one_iff.mpr (neg_nonpos.mpr ht.time.1)]
  refine ⟨hρ.1,hsmall,⟨q*n,⌈R⌉₊*n,hq₁,hq₂,?_⟩,hs⟩
  have hK' : K*(unit ν n)⁻¹ ≤ (q:ℝ)*(b*F.cellUnit) := by
    have hKD := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hq)
    refine (mul_le_mul_of_nonneg_left (hd F hF _ he) hK.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKD.le F.cellUnit_pos.le
  have hs' := hc _ hm n hn (fun j hj hw => ht.interval hr j
    (he.trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by omega : 0 < q)).trans hj)))
    ((Nat.cast_le.mpr hw).trans hq₂)) _ hK' _ (Frame.site_nonneg hρ.1 hf.nonneg)
    (fun x hx => site_floor hρ.1 hsmall hf hs hv hA hq₂ (Finset.mem_sdiff.mp hx).1)
  exact hs'.mono fun _ hΩ => screened_mono hΩ
    ((div_le_div_of_nonneg_left hC.le (pow_pos (zero_lt_one.trans_le hv) _)
      (pow_le_pow_left₀ (zero_le_one.trans hv) (Nat.le_ceil _) _)).trans
      (div_le_div_of_nonneg_right (le_max_right ..)
        (pow_nonneg (zero_le_one.trans hv) _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
