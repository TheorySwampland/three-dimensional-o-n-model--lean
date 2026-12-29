module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Local

/-! The regulated insertion depends only on the stationary class of the mark. It is
linear in the output reading, and obeys the product rule in formal
coefficients of the mark. -/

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

variable {a M} {n : ℕ} {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}

theorem nearJet_box (φ : B →ₐ[ℝ] RealJet n) (w : Letter.Period.Neutral s) (u : Fin r → Jet ℂ n)
    {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) (k : ℕ) : ∃ N : ℕ, ∀ (H : Test →ₗ[R] R) (x : Test),
    nearJet a M φ w u χ k H x = ∑ z ∈ box N, χ (site (width m) k z) •
      insertedJet a M φ u H x w.centered z + markJet a M φ u H x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (ρ*(width m:ℝ)^k)
  refine ⟨N,fun H x => ?_⟩
  rw [nearJet,finsum_eq_sum_of_support_subset _ (s := box N) fun z hz => ?_]
  by_contra h
  refine hz ?_
  change χ _ • _ = 0
  rw [cutoff_outside hχ (hN.trans (not_le.mp (mt mem_box_norm.mpr h))),zero_smul]

private def commutator (H : Test →ₗ[R] R) (i : Fin r) : Test →ₗ[R] R where
  toFun x := pderiv i (H x) - H (seriesPartial i x)
  map_add' x y := by rw [map_add,map_add,seriesPartial_add,map_add]; abel
  map_smul' c x := by
    have h (y : Test) (c : R) : H (c • y) = c * H y := map_smul H c y
    rw [seriesPartial_smul,map_add,h,h,h,Derivation.leibniz,RingHom.id_apply]
    simp only [smul_eq_mul]
    ring

section Law

variable {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)} (hu : Moves a M w ψ u)

include hu

private theorem mark_zero (H : Test →ₗ[R] R) {x : Test}
    (h : ∀ J : Test →ₗ[R] R, a.eval M (J x) = 0) : markJet a M (lower a M ψ) u H x = 0 := by
  have hc := hu.chain (H x)
  rw [h H,map_zero,map_zero] at hc
  have hi (i : Fin r) : a.eval M (pderiv i (H x)) = a.eval M (H (seriesPartial i x)) := by
    have hz := h (commutator H i)
    change a.eval M (pderiv i (H x) - H (seriesPartial i x)) = 0 at hz
    rwa [map_sub,sub_eq_zero] at hz
  rw [markJet]
  simp only [← hi]
  exact hc.symm

theorem mark_agrees (H : Test →ₗ[R] R) {x y : Test} (h : Product.Agrees a M x y) :
    markJet a M (lower a M ψ) u H x = markJet a M (lower a M ψ) u H y := by
  have hz := mark_zero hu H (x := x-y) fun J => by rw [map_sub,map_sub,h.scalar J,sub_self]
  rw [← sub_eq_zero,← hz,markJet,markJet,markJet,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hs : seriesPartial i (x-y) = seriesPartial i x-seriesPartial i y := by
    rw [eq_sub_iff_add_eq,← seriesPartial_add,sub_add_cancel]
  rw [hs,map_sub,map_sub,map_sub,Subalgebra.coe_sub,mul_sub]

theorem nearJet_agrees (χ : Vector → ℝ) (k : ℕ) (H : Test →ₗ[R] R) {x y : Test}
    (h : Product.Agrees a M x y) : nearJet a M (lower a M ψ) w u χ k H x =
      nearJet a M (lower a M ψ) w u χ k H y := by
  rw [nearJet,nearJet,mark_agrees hu H h]
  congr 1
  refine finsum_congr fun z => congrArg (χ _ • ·) (sum_congr rfl fun i _ => ?_)
  let J : Test →ₗ[R] R := H.comp (Pair.multiplySeries (linear (S z) (w.centered i)))
  have hJ (x : Test) : H (blend x (linear (S z) (w.centered i))) = J x := by
    rw [LocalTest.blend_comm]
    rfl
  rw [hJ,hJ,h.scalar J]

theorem nearJet_combination {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) (k : ℕ) (H : Test →ₗ[R] R)
    {I : Type*} [Fintype I] (c : I → R) (x : I → Test) :
    nearJet a M (lower a M ψ) w u χ k H (∑ l, c l • x l) = ∑ l,
      ((lower a M ψ (a.eval M (c l))).val * nearJet a M (lower a M ψ) w u χ k H (x l) +
        RealJet.dot n (ψ (a.eval M (c l))) * (lower a M ψ (a.eval M (H (x l)))).val) := by
  obtain ⟨N,hN⟩ := nearJet_box (lower a M ψ) w u hχ k
  let Φ := Pair.jetRead a M (lower a M ψ)
  have hΦ (y : B) : (lower a M ψ y).val = Φ y := rfl
  have hi (z : Site) : insertedJet a M (lower a M ψ) u H (∑ l, c l • x l) w.centered z =
      ∑ l, (lower a M ψ (a.eval M (c l))).val *
        insertedJet a M (lower a M ψ) u H (x l) w.centered z := by
    simp only [insertedJet,hΦ]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    let J : Test →ₗ[R] R := H.comp (Pair.multiplySeries (linear (S z) (w.centered i)))
    have hJ (x : Test) : H (blend x (linear (S z) (w.centered i))) = J x := by
      rw [LocalTest.blend_comm]
      rfl
    simp only [hJ,map_sum,map_smul,smul_eq_mul,map_mul,mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have hm : markJet a M (lower a M ψ) u H (∑ l, c l • x l) = ∑ l,
      ((lower a M ψ (a.eval M (c l))).val * markJet a M (lower a M ψ) u H (x l) +
        RealJet.dot n (ψ (a.eval M (c l))) * (lower a M ψ (a.eval M (H (x l)))).val) := by
    have hs (i : Fin r) : seriesPartial i (∑ l, c l • x l) =
        ∑ l, (pderiv i (c l) • x l + c l • seriesPartial i (x l)) := by
      let D : Test →+ Test := AddMonoidHom.mk' (seriesPartial i) (seriesPartial_add i)
      change D _ = _
      rw [map_sum]
      exact sum_congr rfl fun l _ => seriesPartial_smul i (c l) (x l)
    simp only [markJet,hu.chain,hΦ]
    simp only [hs,map_sum,map_add,map_smul,smul_eq_mul,map_mul,mul_sum,sum_mul,← sum_add_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  simp only [hN,hi,hm,smul_sum,mul_add]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,← add_assoc]
  simp only [mul_smul_comm]

end Law

theorem nearJet_reading (φ : B →ₐ[ℝ] RealJet n) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) (k : ℕ)
    {I : Type*} [Fintype I] {H : Test →ₗ[R] R} (K : I → Test →ₗ[R] R) (d : I → B)
    (h : ∀ x, a.eval M (H x) = ∑ j, d j * a.eval M (K j x)) (x : Test) :
    nearJet a M φ w u χ k H x = ∑ j, (φ (d j)).val * nearJet a M φ w u χ k (K j) x := by
  obtain ⟨N,hN⟩ := nearJet_box φ w u hχ k
  let Φ := Pair.jetRead a M φ
  have hΦ (y : B) : (φ y).val = Φ y := rfl
  have hs (y : Fin r → Test) : ∑ i, u i * (φ (a.eval M (H (y i)))).val =
      ∑ j, (φ (d j)).val * ∑ i, u i * (φ (a.eval M (K j (y i)))).val := by
    simp only [hΦ]
    simp only [h,map_sum,map_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hm : markJet a M φ u H x = ∑ j, (φ (d j)).val * markJet a M φ u (K j) x := hs _
  have hi (z : Site) : insertedJet a M φ u H x w.centered z =
      ∑ j, (φ (d j)).val * insertedJet a M φ u (K j) x w.centered z := hs _
  simp only [hN,hm,hi,smul_sum,mul_add,sum_add_distrib]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  simp only [mul_smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
