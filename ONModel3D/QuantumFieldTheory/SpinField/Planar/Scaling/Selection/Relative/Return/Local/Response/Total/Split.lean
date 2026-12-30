module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Leibniz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Local

/-! At every depth the derivative of a correlation along an arc is one sum over all
insertions, split into a part away from the labels and one part near each label. -/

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
open UniqueCFT.Rigidity.Profile (Vector Cutoff site exterior)
open Letter.Period (seriesPartial)
open Pair (raw)
open Product (joint groupedSeries indices)
open Smooth (Label Grid.point)

variable {a M} {n q : ℕ} {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

private theorem cut_place {t₀ N k d : ℕ} (hN : N = k+d) (ht : t₀ ≤ N) (y : Fin q → Site) (z : Site)
    (l : Fin q) : ((b⁻¹)^d)⁻¹ • (Grid.point (width m) N z -
      UniqueCFT.Rigidity.Profile.place (Grid.point (width m) t₀ (meshOf y)) l) =
        site (width m) k (z-behind m t₀ y N l) := by
  have hb : b ≠ 0 := (Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)).ne'
  funext i
  change ((b⁻¹)^d)⁻¹*((z i:ℝ)/b^N-(y l i:ℝ)/b^t₀) = ((z i-((width m)^(N-t₀) • y l) i : ℤ):ℝ)/b^k
  have h₁ : (((width m)^(N-t₀) • y l) i : ℤ) = (width m:ℤ)^(N-t₀)*y l i := by
    rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow]
  have h₂ : b^N = b^(N-t₀)*b^t₀ := by rw [← pow_add,Nat.sub_add_cancel ht]
  have h₃ : (y l i:ℝ)/b^t₀ = b^(N-t₀)*(y l i:ℝ)/b^N := by rw [h₂]; field_simp
  rw [h₁,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,h₃,← sub_div,inv_pow,inv_inv,hN,pow_add]
  field_simp

theorem total_split (hu : Moves a M w ψ u) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (P : Fin (q+1) → Label s) (y : Fin (q+1) → Site) {t₀ N k d : ℕ} (hN : N = k+d) (ht : t₀ ≤ N)
    (ℓ : Dual ℝ (Jet ℂ n)) :
    let L := fun i => weigh a M (lower a M ψ) ℓ (u i)
    ℓ (RealJet.dot n (ψ (joint a M (Smooth.batch P N) (behind m t₀ y N)))) =
      (b^(3*N))⁻¹ * ∑' z : Site,
        exterior χ (Grid.point (width m) t₀ (meshOf y)) ((b⁻¹)^d) (Grid.point (width m) N z) *
          ∑ i, L i (frontReading a M w P t₀ y N i z) +
      ∑ l, near a M w L χ k (slotMap P l N (behind m t₀ y N)) ((P l).input N) := by
  intro L
  let Y := behind m t₀ y N
  let x := groupedSeries s (indices (q+1)) (Smooth.batch P N) Y
  let W := exterior χ (Grid.point (width m) t₀ (meshOf y)) ((b⁻¹)^d)
  let T (z : Site) := ∑ i, L i (a.eval M (raw s z x (w.centered i)))
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  have hlaw : HasSum T (ℓ (RealJet.dot n (ψ (joint a M (Smooth.batch P N) Y))) -
      ∑ i, L i (a.eval M (reading s.dynamics.Q (seriesPartial i x)))) := hu.law ℓ x
  have hfront (z : Site) : ∑ i, L i (frontReading a M w P t₀ y N i z) = b^(3*N)*T z := by
    rw [pow_mul]
    simp only [frontReading,joint_raw]
    exact balanced_insertion (hu.balanced ℓ) N (raw s z x)
  have hins (l : Fin (q+1)) (c : Site) :
      inserted a M L (slotMap P l N Y) ((P l).input N) w.centered c = T (Y l+c) :=
    sum_congr rfl fun i _ => congrArg (L i) ((slotMap_insert P l N Y _ c).trans (joint_raw a M _ _ _ _))
  let G (l : Fin (q+1)) (z : Site) := χ (site (width m) k (z-Y l))*T z
  have hshift (l : Fin (q+1)) : (fun c => G l (Equiv.addLeft (Y l) c)) = fun c =>
      χ (site (width m) k c)*inserted a M L (slotMap P l N Y) ((P l).input N) w.centered c := by
    funext c
    change χ (site (width m) k (Y l+c-Y l))*T (Y l+c) = _
    rw [add_sub_cancel_left,hins]
  have hG (l) : Summable (G l) := by
    rw [← (Equiv.addLeft (Y l)).summable_iff]
    change Summable (fun c => G l (Equiv.addLeft (Y l) c))
    rw [hshift]
    exact summable_of_hasFiniteSupport (support_finite hχ m k _)
  have hnear (l) : ∑' z, G l z = ∑' c : Site, χ (site (width m) k c)*
      inserted a M L (slotMap P l N Y) ((P l).input N) w.centered c := by
    rw [← (Equiv.addLeft (Y l)).tsum_eq]
    exact congrArg tsum (hshift l)
  have hW (z : Site) : W (Grid.point (width m) N z)*T z = T z-∑ l, G l z := by
    change (1-∑ l, χ _)*T z = _
    rw [sub_mul,one_mul,sum_mul]
    exact congrArg (T z-·) (sum_congr rfl fun l _ => by rw [cut_place hN ht])
  have hmark : ∑ l, markReading a M L (slotMap P l N Y) ((P l).input N) =
      ∑ i, L i (a.eval M (reading s.dynamics.Q (seriesPartial i x))) := by
    simp only [markReading]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [partial_slots,map_sum]
  have hfar : (b^(3*N))⁻¹ * ∑' z : Site, W (Grid.point (width m) N z)*
      ∑ i, L i (frontReading a M w P t₀ y N i z) = ∑' z, T z-∑ l, ∑' z, G l z := by
    have h₁ (z : Site) : (b^(3*N))⁻¹*(W (Grid.point (width m) N z)*
        ∑ i, L i (frontReading a M w P t₀ y N i z)) = T z-∑ l, G l z := by
      rw [hfront,← hW]
      field_simp
    rw [← tsum_mul_left,tsum_congr h₁,hlaw.summable.tsum_sub (summable_sum fun l _ => hG l),
      Summable.tsum_finsetSum fun l _ => hG l]
  have hsum : ∑ l, near a M w L χ k (slotMap P l N Y) ((P l).input N) =
      ∑ l, ∑' z, G l z+∑ l, markReading a M L (slotMap P l N Y) ((P l).input N) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => by rw [hnear,near]
  change ℓ (RealJet.dot n (ψ (joint a M (Smooth.batch P N) Y))) =
    (b^(3*N))⁻¹ * ∑' z : Site, W (Grid.point (width m) N z)*
      ∑ i, L i (frontReading a M w P t₀ y N i z)+
        ∑ l, near a M w L χ k (slotMap P l N Y) ((P l).input N)
  rw [hfar,hlaw.tsum_eq,hsum,hmark]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
