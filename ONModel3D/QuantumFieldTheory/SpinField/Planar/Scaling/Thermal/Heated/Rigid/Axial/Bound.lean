module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Pieces
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! A normalized magnetic leg at the axial site costs a bounded factor
in a reading of an observable supported in the central box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole shrink
open Stress.Fusion.Odd hiding site shrink
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}

open Stress.Fixed (Observable)
open Horizon (Scale)
open Substitute (pulse atom pegs pitch gain)
open Buffer (shrink shrink_pos)
open Truncate (Strong high)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {r : Bond.Radial Q Δ μ} {W : Ultrafilter ℕ}
    {s : ℝ} {u : ℕ → Site} {w : ℕ → ℕ} {l : ℕ → Observable → ℝ}


open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Finset

theorem site_norm (i : Fin 3) : ‖site i‖ = 1/2 := by
  refine le_antisymm ((Collision.norm_le_radius _).trans_eq (site_radius i)) ?_
  refine le_trans ?_ (norm_le_pi_norm (site i) i)
  norm_num [site,axis]

private theorem inside (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i))) :
    ∀ᶠ n in atTop, Inside (2*m.u n) (2*m.u n) ![u n,0] (fun _ => m.u n/64) := by
  have h := hu.norm
  rw [site_norm] at h
  filter_upwards [h.eventually (Ioo_mem_nhds (by norm_num : (1/3:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) < 1)),m.late.eventually_ge_atTop 128] with n hn hlarge
  have hp : (0:ℝ) < m.u n := Nat.cast_pos.mpr (m.pos n)
  have h₀ : ‖m.atSite n (u n)‖ = (m.u n:ℝ)⁻¹ * ‖u n‖ :=
    norm_sample_site (reciprocal _ (m.pos n)) _
  rw [h₀,lt_inv_mul_iff₀ hp,inv_mul_lt_iff₀ hp,mul_one] at hn
  have hfit (j : Fin 2) (r R : ℕ) (hr : m.u n + r ≤ R) :
      move (![u n,0] j) (box r) ⊆ box R := by
    have hz : ‖![u n,0] j‖ ≤ (m.u n:ℝ) := by
      fin_cases j
      · exact hn.2.le
      simp
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact mem_box_norm.mpr ((norm_add_le _ _).trans ((add_le_add hz
      (mem_box_norm.mp hv)).trans (by exact_mod_cast hr)))
  refine ⟨?_,fun j => hfit j _ _ (by omega),fun j => hfit j _ _ (by omega),
    fun j => hfit j _ _ (by omega)⟩
  have hc : 4*((m.u n/64:ℕ):ℝ) + 4*((m.u n/64:ℕ):ℝ) + 2 < ‖u n‖ := by
    have hh : 3*(4*((m.u n/64:ℕ):ℝ) + 4*((m.u n/64:ℕ):ℝ) + 2) ≤ m.u n := by
      exact_mod_cast (show 3*(4*(m.u n/64)+4*(m.u n/64)+2) ≤ m.u n by omega)
    linarith only [hn.1,hh]
  intro a _
  refine ⟨show 0 < m.u n/64 by omega,fun b hab => ?_⟩
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · simpa using hc
  · rw [dist_comm]; simpa using hc
  exact (hab rfl).elim

theorem pole_bound (r : Bond.Radial Q Δ μ)
    (hu : Tendsto (fun n => m.atSite n (u n)) atTop (𝓝 (site i))) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ (L : Observable → ℝ) (N : ℝ), 0 ≤ N →
      Reader (m.β n) (2*m.u n) L → Strong (m.β n) 128 L (2*m.u n) N →
      ∀ X : Observable, Continuous X → DependsOn X (box (m.u n/64) : Set Site) →
      |L (poleTest m r u n * X)| ≤ C*N*high (m.β n) 128 X (m.u n/64) := by
  obtain ⟨C,hC,h⟩ := Higher.pieces
  have hC' := zero_lt_one.trans_le hC
  have hp : 0 < r.unit.val := r.unit.property
  obtain ⟨A,hA,hb⟩ := m.spin_bound (by norm_num : (0:ℝ) < 1/128) (by norm_num)
  refine ⟨C*r.unit.val*A*C,by positivity,?_⟩
  filter_upwards [m.rows,inside hu,hb,m.late.eventually_ge_atTop 128] with n hn hi ha hlarge
    L N hN hl hL X hX hd
  let Y := Exterior.spin ν S p (m.u n) (m.pos n) 0
  let F : Fin 2 → Observable := ![r.unit.val • Y,X]
  have hc : Continuous Y := by unfold Y Exterior.spin; fun_prop
  have hf (j) : Continuous (F j) := by
    fin_cases j
    · exact hc.const_smul _
    exact hX
  have hfd (j) : DependsOn (F j) (box (m.u n/64) : Set Site) := by
    fin_cases j
    · intro τ ζ he
      change r.unit.val * Y τ = r.unit.val * Y ζ
      simp only [Y,Exterior.spin,he 0 (mem_box_norm.mpr (by simp))]
    exact hd
  have he := h _ ⟨hn.pos.le,hn.le⟩ (2*m.u n) (2*m.u n) _ _ 128 (by decide) (by omega) hN hl hL _ _ _ F hi hf hfd
  have eq : poleTest m r u n * X = fun σ => ∏ j, F j (moveSpin (![u n,0] j) σ) := by
    funext σ
    rw [Fin.prod_univ_two]
    have hh : moveSpin 0 σ = σ := by funext j; simp [moveSpin]
    simp [F,Y,Exterior.spin,poleTest,Horizon.Scale.unit,Dose.Sphere.unit,hh,mul_assoc,
      show moveSpin (u n) σ 0 = σ (u n) by simp [moveSpin]]
    exact .inl (.inl (.inl rfl))
  have hb' := ha (m.u n/64) (by
    rw [one_div,inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 128)]
    exact_mod_cast (show m.u n ≤ 128*(m.u n/64) by omega)) 0
  have hy : high (m.β n) 128 Y (m.u n/64) ≤ A := by
    refine le_of_pow_le_pow_left₀ (by decide : 128 ≠ 0) hA.le ?_
    rw [Truncate.high_pow _ (by decide : 0 < 128)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      (integrable_const (A^128)) (.of_forall fun τ => ?_)).trans_eq (by simp)
    exact pow_le_pow_left₀ (abs_nonneg _) (hb' τ) 128
  rw [eq]
  refine he.trans ?_
  rw [Fin.prod_univ_two]
  change N*(C * high _ 128 (r.unit.val • Y) _ * (C * high _ 128 X _)) ≤ _
  rw [Ground.high_smul _ _ (by decide : 0 < 128),abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy hp.le) hC'.le) (mul_nonneg hC'.le (Truncate.high_nonneg ..)))
    hN).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
