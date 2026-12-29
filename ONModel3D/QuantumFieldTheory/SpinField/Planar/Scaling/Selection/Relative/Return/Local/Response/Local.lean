module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Settle

/-! The regulated insertion near one mark with values in the jets of an arc. It is
a derivation in the mark, and its value settles in the finite-dimensional
jet space as the depth grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open Letter.Period (seriesPartial seriesPartial_smul seriesPartial_add)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label)

/-- Convergence tested by every real functional. -/
def Settles {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℕ → E) (x : E) : Prop :=
  ∀ ℓ : Dual ℝ E, Tendsto (fun k => ℓ (f k)) atTop (𝓝 (ℓ x))

theorem exists_settles {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {f : ℕ → E}
    (h : ∀ ℓ : Dual ℝ E, ∃ x : ℝ, Tendsto (fun k => ℓ (f k)) atTop (𝓝 x)) : ∃ x, Settles f x := by
  let e := finBasis ℝ E
  choose x hx using fun i => h (e.coord i)
  refine ⟨∑ i, x i • e i,fun ℓ => ?_⟩
  have hs (y : E) : ℓ y = ∑ i, e.coord i y * ℓ (e i) := by
    conv_lhs => rw [← e.sum_repr y,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have ht := tendsto_finsetSum univ fun i _ => (hx i).mul_const (ℓ (e i))
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,hs (f _)]
  exact ht

theorem Settles.linear {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {f : ℕ → E} {x : E} (h : Settles f x) (T : E →ₗ[ℝ] F) : Settles (fun k => T (f k)) (T x) :=
  fun ℓ => h (ℓ.comp T)

theorem Settles.sum {E I : Type*} [AddCommGroup E] [Module ℝ E] {J : Finset I} {f : I → ℕ → E}
    {x : I → E} (h : ∀ i ∈ J, Settles (f i) (x i)) :
    Settles (fun k => ∑ i ∈ J, f i k) (∑ i ∈ J, x i) := by
  intro ℓ
  simp only [map_sum]
  exact tendsto_finsetSum J fun i hi => h i hi ℓ

theorem Settles.add {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : ℕ → E} {x y : E}
    (h : Settles f x) (h' : Settles g y) : Settles (fun k => f k+g k) (x+y) := by
  intro ℓ
  simp only [map_add]
  exact (h ℓ).add (h' ℓ)

theorem Settles.const {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    Settles (fun _ => x) x := fun _ => tendsto_const_nhds

theorem Settles.unique {E : Type*} [AddCommGroup E] [Module ℝ E] {f : ℕ → E} {x y : E}
    (h : Settles f x) (h' : Settles f y) : x = y := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro ℓ
  rw [map_sub,sub_eq_zero]
  exact tendsto_nhds_unique (h ℓ) (h' ℓ)

theorem Settles.mul {E : Type*} [CommRing E] [Algebra ℝ E] [FiniteDimensional ℝ E]
    {f g : ℕ → E} {x y : E} (h : Settles f x) (h' : Settles g y) :
    Settles (fun k => f k*g k) (x*y) := by
  let e := finBasis ℝ E
  intro ℓ
  have hs (y z : E) : ℓ (z*y) = ∑ i, e.coord i y * ℓ (z * e i) := by
    conv_lhs => rw [← e.sum_repr y,mul_sum,map_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm,map_smul]; rfl
  have hf : (fun k => ℓ (f k*g k)) = fun k => ∑ i, e.coord i (g k) * ℓ (f k * e i) :=
    funext fun k => hs (g k) (f k)
  rw [hf,hs y x]
  exact tendsto_finsetSum univ fun i _ => (h' (e.coord i)).mul (h.linear (LinearMap.mulRight ℝ (e i)) ℓ)

variable {n : ℕ} (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (w : Letter.Period.Neutral s) (u : Fin r → Jet ℂ n)

/-- Insert the moving neutral test at one site. -/
def insertedJet (H : Test →ₗ[R] R) (x : Test) (y : Fin r → Test) (z : Site) : Jet ℂ n :=
  ∑ i, u i * (φ (a.eval M (H (blend x (linear (S z) (y i)))))).val

/-- The derivative of the mark itself. -/
def markJet (H : Test →ₗ[R] R) (x : Test) : Jet ℂ n :=
  ∑ i, u i * (φ (a.eval M (H (seriesPartial i x)))).val

def nearJet (χ : Vector → ℝ) (k : ℕ) (H : Test →ₗ[R] R) (x : Test) : Jet ℂ n :=
  (∑ᶠ z : Site, χ (site (width m) k z) • insertedJet a M φ u H x w.centered z) + markJet a M φ u H x

theorem support_finite {E : Type*} [AddCommGroup E] [Module ℝ E] {χ : Vector → ℝ} {ρ : ℝ}
    (hχ : Cutoff χ ρ) (m k : ℕ) (f : Site → E) :
    (Function.support fun z => χ (site (width m) k z) • f z).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (ρ*(width m:ℝ)^k)
  refine (box N).finite_toSet.subset fun z hz => ?_
  by_contra h
  refine hz ?_
  change χ _ • f z = 0
  rw [cutoff_outside hχ (hN.trans (not_le.mp (mt mem_box_norm.mpr h))),zero_smul]

variable {a M φ w u}

theorem nearJet_apply {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) (k : ℕ) (H : Test →ₗ[R] R)
    (x : Test) (ℓ : Dual ℝ (Jet ℂ n)) : ℓ (nearJet a M φ w u χ k H x) =
      near a M w (fun i => weigh a M φ ℓ (u i)) χ k H x := by
  have h₁ (z : Site) : ℓ (insertedJet a M φ u H x w.centered z) =
      inserted a M (fun i => weigh a M φ ℓ (u i)) H x w.centered z := by
    rw [insertedJet,map_sum]
    rfl
  have h₂ : ℓ (markJet a M φ u H x) = markReading a M (fun i => weigh a M φ ℓ (u i)) H x := by
    rw [markJet,map_sum]
    rfl
  have h₃ := map_finsum ℓ.toAddMonoidHom
    (support_finite hχ m k (insertedJet a M φ u H x w.centered))
  change ℓ (∑ᶠ z, _) = ∑ᶠ z, ℓ (_ • _) at h₃
  simp only [map_smul,smul_eq_mul,h₁] at h₃
  rw [nearJet,map_add,h₂,h₃,near]
  congr 1
  exact (tsum_eq_finsum (support_finite hχ m k
    (inserted a M (fun i => weigh a M φ ℓ (u i)) H x w.centered))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
