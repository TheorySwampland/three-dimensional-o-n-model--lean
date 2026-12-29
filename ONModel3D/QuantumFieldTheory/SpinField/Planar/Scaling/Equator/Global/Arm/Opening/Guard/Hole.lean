module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

/-! # Two panels are almost independent after a record with few holes

Only walks through the missing sites, or walks leaving a large cube,
connect the two sides of the layer. Both contributions are small. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (betaChi boxSum twoPoint)
open UniqueCFT.Entropy (cmi)
open Window.Ramp (Panel truth)
open Window.Ramp.White (table)
open Window.Bridge (excess excess_limit cmi_excess miss)
open Stress.Fixed.Construction.Displacement
open scoped Topology

namespace Hole

variable {J : Finset Site} {o : Site} {r : ℕ} {c L : ℝ} {Y : Panel}

noncomputable def upper (o : Site) (r : ℕ) (c : ℝ) : Finset Site :=
  (move o (box r)).filter fun x => c * r ≤ (x 0 : ℝ)

noncomputable def lower (o : Site) (r : ℕ) (c : ℝ) : Finset Site :=
  (move o (box r)).filter fun x => (x 0 : ℝ) ≤ -(c * r)

theorem sides (o : Site) (r : ℕ) (c : ℝ) : Sides o r c (upper o r c) (lower o r c) :=
  ⟨filter_subset _ _,filter_subset _ _,fun _ h => (mem_filter.mp h).2,
    fun _ h => (mem_filter.mp h).2⟩

theorem size {U : Finset Site} (h : U ⊆ move o (box r)) (hr : 1 ≤ r) :
    (U.card : ℝ) ≤ 125 * (r:ℝ)^3 := by
  have h₁ : (move o (box r)).card ≤ (box (2*r)).card := by
    refine card_le_card_of_injOn (fun x => x - o) (fun x hx => ?_)
      (fun _ _ _ _ he => sub_left_injective he)
    exact box_grow (by omega) (mem_cube.mp hx)
  exact (Nat.cast_le.mpr ((card_le_card h).trans h₁)).trans (Critical.box_double_card_le hr)

/-- The numerical sum of the two sources of leakage. -/
theorem balance {F K A δ ε H S m : ℝ} {n : ℕ} (hr : 1 ≤ r) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (hH : 1 ≤ H) (hδ : 0 ≤ δ) (hA : A = F * 125^2 * H^(n+1))
    (h₁ : 2 * (A * δ) ≤ ε/2) (h₂ : F * 125^2 * (K/H) ≤ ε/2)
    (hm : m ≤ δ * (r:ℝ)^2) {u v b : ℝ} (hv : 0 ≤ v)
    (hu' : u ≤ 125 * (r:ℝ)^3) (hv' : v ≤ 125 * (r:ℝ)^3) (hb : 0 ≤ b)
    (hb' : b ≤ 125 * (r:ℝ)^3) (hS : S ≤ b * (r * m) + u * v * δ) :
    F / ((r:ℝ)+1)^6 * (H^(n+1) * S + u * v * (K/H)) ≤ ε := by
  have hr' : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr hr
  have hz : 0 < H := zero_lt_one.trans_le hH
  have hp : u * v ≤ 125^2 * (r:ℝ)^6 :=
    (mul_le_mul hu' hv' hv (by positivity)).trans_eq (by ring)
  have hq : b * (r * m) ≤ 125^2 * (r:ℝ)^6 * δ := by
    calc
      b * (r * m) ≤ b * (r * (δ * (r:ℝ)^2)) := by gcongr
      _ ≤ 125 * (r:ℝ)^3 * (r * (δ * (r:ℝ)^2)) := by gcongr
      _ = 125 * (r:ℝ)^6 * δ := by ring
      _ ≤ 125^2 * (r:ℝ)^6 * δ := by
        gcongr
        norm_num
  have hs : S ≤ 125^2 * (r:ℝ)^6 * (2*δ) := by
    have h₃ := mul_le_mul_of_nonneg_right hp hδ
    linarith only [hS,hq,h₃]
  calc
    _ ≤ F / ((r:ℝ)+1)^6 * (H^(n+1) * (125^2 * (r:ℝ)^6 * (2*δ)) +
        125^2 * (r:ℝ)^6 * (K/H)) := by gcongr
    _ = (F * 125^2 * (H^(n+1) * (2*δ) + K/H)) * ((r:ℝ)^6 / ((r:ℝ)+1)^6) := by ring
    _ ≤ F * 125^2 * (H^(n+1) * (2*δ) + K/H) := by
      refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ?_)
      exact pow_le_pow_left₀ (by positivity) (by linarith only) _
    _ ≤ ε := by
      rw [hA] at h₁
      linarith only [h₁,h₂]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The bound for any noise unit comparable to the susceptibility of
the cube. The number of missing sites is counted in the large cube. -/
theorem unit (hν : IsFreeBoundaryState betaChi ν) :
    ∀ L c ε : ℝ, 0 < L → 0 < c → 0 < ε → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ᶠ r : ℕ in atTop,
      ∀ X : ℝ, 0 < X → boxSum ν r ≤ L * X →
      ∀ (o : Site) (J : Finset Site), o 0 = 0 → Flat J →
        ((missing J o (N*r)).card : ℝ) ≤ η * r^2 →
          ∀ Y Y' : Panel, Y.Fits ((move o (box r)).filter fun x => c * r ≤ (x 0 : ℝ)) L →
            Y'.Fits ((move o (box r)).filter fun x => (x 0 : ℝ) ≤ -(c * r)) L →
              cmi (table hν X).H Y.read (truth J) Y'.read ≤ ε := by
  intro L c₀ ε hL hc₀ hε
  obtain ⟨D,C,γ,a⟩ := Window.Bridge.calibrated hν
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ zero_lt_one
  have hc' : c ≤ 1 := min_le_right _ _
  have hγ := sub_pos.mpr (Window.Bridge.Overlap.exponent_gt a.profile.lower a.profile.upper)
  obtain ⟨n,hn⟩ := exists_nat_ge (1 / (Window.Bridge.Overlap.exponent γ - 1))
  rw [div_le_iff₀ hγ] at hn
  let F := Window.Bridge.General.factor C γ D (2*L^2)
  have hF : 0 ≤ F := Window.Bridge.General.factor_nonneg a.profile.one
  let K := far c γ
  have hK : 0 ≤ K := far_nonneg hc γ
  let H := 1 + F * 125^2 * K / (ε/2)
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have h₂ : F * 125^2 * (K/H) ≤ ε/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hH']
    have he : ε/2 * H = ε/2 + F * 125^2 * K := by
      unfold H
      rw [mul_add,mul_one,mul_div_cancel₀ _ (half_pos hε).ne']
    linarith only [he,hε]
  let A := F * 125^2 * H^(n+1)
  have hA : 0 ≤ A := by positivity
  let δ := ε / (4*(A+1))
  have hδ : 0 < δ := by positivity
  have h₁ : 2 * (A*δ) ≤ ε/2 := by
    have he : δ * (4*(A+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  obtain ⟨N,hN,hl⟩ := leave hν hδ
  refine ⟨δ,N,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr X hx hX o J ho hJ hm Y Y' hY hY'
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hcr : c * r ≤ c₀ * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr'.le
  have s := sides o r c
  have y₁ : Y.Fits (upper o r c) L := ⟨fun x hx => by
    obtain ⟨h,h'⟩ := mem_filter.mp (hY.1 hx)
    exact mem_filter.mpr ⟨h,hcr.trans h'⟩,hY.2⟩
  have y₂ : Y'.Fits (lower o r c) L := ⟨fun x hx => by
    obtain ⟨h,h'⟩ := mem_filter.mp (hY'.1 hx)
    exact mem_filter.mpr ⟨h,h'.trans (neg_le_neg hcr)⟩,hY'.2⟩
  have hd : Disjoint Y.support Y'.support :=
    ((s.apart hr hc).mono_left y₁.1).mono_right y₂.1
  change cmi (Window.Ramp.White.H ν X) Y.read (truth J) Y'.read ≤ ε
  rw [cmi_excess _ _ (Window.Ramp.read_disjoint hd)]
  have hu : ∀ x ∈ upper o r c, 1 ≤ x 0 ∧ x 0 ≤ r := by
    intro x hx
    have h := s.above x hx
    have h' : (0:ℝ) < x 0 := (mul_pos hc hr').trans_le h
    have hz := ((box_mem_iff _ _).mp (mem_cube.mp (s.left hx)) 0).2
    rw [Pi.sub_apply,ho,sub_zero] at hz
    exact ⟨by exact_mod_cast h',hz⟩
  have hv : ∀ y ∈ lower o r c, y 0 ≤ 0 := by
    intro y hy
    have h : (y 0 : ℝ) ≤ 0 := (s.below y hy).trans (neg_nonpos.mpr (mul_pos hc hr').le)
    exact_mod_cast h
  refine le_of_tendsto (excess_limit hν X Y.read (truth J) Y'.read) ?_
  filter_upwards [total (J := J) hν (Nat.mul_le_mul_right r hN) s.left s.right hu hv (hl r hr),
    eventually_ge_atTop J,eventually_ge_atTop (move o (box (20*r)))] with Λ ht hs hΛ
  refine (information a hL hx hX s y₁ y₂ hr hc hc' hJ hs hΛ hH hn).trans ?_
  push_cast at ht
  exact balance hr hF hK hH hδ.le rfl h₁ h₂ hm (Nat.cast_nonneg _)
    (size s.left hr) (size s.right hr) (Nat.cast_nonneg _) (Critical.box_double_card_le hr) ht

end Hole

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- A sparse set of missing sites in the layer carries almost no
information from one side to the other. -/
theorem hole (hν : IsFreeBoundaryState betaChi ν) : Hole hν := by
  intro L c ε hL hc hε
  obtain ⟨η,N,hη,h⟩ := Hole.unit hν (max L 1) c ε (hL.trans_le (le_max_left _ _)) hc hε
  refine ⟨η,N,hη,h.mono fun r hr o J ho hJ hm Y Y' hY hY' => ?_⟩
  have hx := NonGaussian.Threshold.boxSum_pos hν r
  exact hr (boxSum ν r) hx (le_mul_of_one_le_left hx.le (le_max_right _ _)) o J ho hJ hm Y Y'
    ⟨hY.1,fun i hi => ⟨(hY.2 i hi).1,(hY.2 i hi).2.trans (le_max_left _ _)⟩⟩
    ⟨hY'.1,fun i hi => ⟨(hY'.2 i hi).1,(hY'.2 i hi).2.trans (le_max_left _ _)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
