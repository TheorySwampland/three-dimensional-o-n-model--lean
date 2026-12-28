module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.BondCurrent

/-!
# The flux of an angle which is constant in a box

In the normal direction the angle rises in two steps of one half, so the
flux through both normal faces is the average of two consecutive bonds. In
the two tangential directions it falls to zero in one step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open StatisticalMechanics StatisticalMechanics.Stiffness
open Finset (Icc)

variable {L l : ℕ}

/-- The angle in the normal direction. -/
def ramp (L : ℕ) (s : ℤ) : ℝ :=
  if s = 0 ∨ s = L then 1 / 2 else if 0 < s ∧ s < L then 1 else 0

/-- The angle in a tangential direction. -/
def plate (l : ℕ) (t : ℤ) : ℝ := if t ∈ Icc (-(l : ℤ)) l then 1 else 0

theorem ramp_bounds (L : ℕ) (s : ℤ) : 0 ≤ ramp L s ∧ ramp L s ≤ 1 := by
  unfold ramp
  split_ifs <;> norm_num

theorem ramp_out {s : ℤ} (hs : s ∉ Icc (0 : ℤ) L) : ramp L s = 0 := by
  rw [Finset.mem_Icc] at hs
  unfold ramp
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem plate_out {t : ℤ} (ht : t ∉ Icc (-(l : ℤ)) l) : plate l t = 0 := ite_eq_right ht

theorem ramp_sum (hL : 2 ≤ L) (X : ℤ → ℝ) :
    ∑ s ∈ Icc (-1 : ℤ) L, (ramp L s - ramp L (s + 1)) * X s =
      1 / 2 * (X L + X (L - 1)) - 1 / 2 * (X 0 + X (-1)) := by
  have hd (s : ℤ) (hs : s ∈ Icc (-1 : ℤ) L) : (ramp L s - ramp L (s + 1)) * X s =
      (if s = L then 1 / 2 * X s else 0) + (if s = L - 1 then 1 / 2 * X s else 0) -
        ((if s = 0 then 1 / 2 * X s else 0) + (if s = -1 then 1 / 2 * X s else 0)) := by
    rw [Finset.mem_Icc] at hs
    have h2 : (2 : ℤ) ≤ L := by exact_mod_cast hL
    have hv : ramp L s - ramp L (s + 1) = (if s = L then 1 / 2 else 0) +
        (if s = L - 1 then 1 / 2 else 0) - ((if s = 0 then 1 / 2 else 0) +
          (if s = -1 then (1 : ℝ) / 2 else 0)) := by
      unfold ramp
      split_ifs <;> first | omega | norm_num
    rw [hv]
    simp only [sub_mul, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl hd, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq']
  rw [ite_eq_left (Finset.mem_Icc.mpr (by omega)), ite_eq_left (Finset.mem_Icc.mpr (by omega)),
    ite_eq_left (Finset.mem_Icc.mpr (by omega)), ite_eq_left (Finset.mem_Icc.mpr (by omega))]
  ring

theorem plate_step (l : ℕ) (X : ℤ → ℝ) :
    ∑ t ∈ Icc (-(l : ℤ) - 1) l, (plate l t - plate l (t + 1)) * X t =
      X l - X (-(l : ℤ) - 1) := by
  have hd (t : ℤ) (ht : t ∈ Icc (-(l : ℤ) - 1) l) : (plate l t - plate l (t + 1)) * X t =
      (if t = l then X t else 0) - (if t = -(l : ℤ) - 1 then X t else 0) := by
    rw [Finset.mem_Icc] at ht
    have hv : plate l t - plate l (t + 1) = (if t = l then 1 else 0) -
        (if t = -(l : ℤ) - 1 then (1 : ℝ) else 0) := by
      unfold plate
      simp only [Finset.mem_Icc]
      split_ifs <;> first | omega | norm_num
    rw [hv]
    simp only [sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl hd, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq']
  rw [ite_eq_left (Finset.mem_Icc.mpr (by omega)), ite_eq_left (Finset.mem_Icc.mpr (by omega))]

theorem plate_sum (l : ℕ) (X : ℤ → ℝ) :
    ∑ t ∈ Icc (-(l : ℤ) - 1) l, plate l t * X t = ∑ t ∈ Icc (-(l : ℤ)) l, X t := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : -(l : ℤ) - 1 ≤ -(l : ℤ)))
    fun t _ ht => by rw [plate_out ht, zero_mul]]
  exact Finset.sum_congr rfl fun t ht => by rw [plate, ite_eq_left ht, one_mul]

theorem ramp_part (L : ℕ) (X : ℤ → ℝ) :
    ∑ s ∈ Icc (-1 : ℤ) L, ramp L s * X s = ∑ s ∈ Icc (0 : ℤ) L, ramp L s * X s :=
  (Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : (-1 : ℤ) ≤ 0))
    fun s _ hs => by rw [ramp_out hs, zero_mul]).symm

/-- The site with given coordinates. -/
def site (q : ℤ × ℤ × ℤ) : Site := ![q.1, q.2.1, q.2.2]

theorem site_injective : Function.Injective site := fun _ _ h =>
  Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

theorem site_surjective (y : Site) : site (y 0, y 1, y 2) = y := by
  funext i
  fin_cases i <;> rfl

theorem site_normal (s t u : ℤ) : site (s, t, u) + Pi.single 0 1 = site (s + 1, t, u) := by
  funext i
  fin_cases i <;> simp [site]

theorem site_first (s t u : ℤ) : site (s, t, u) + Pi.single 1 1 = site (s, t + 1, u) := by
  funext i
  fin_cases i <;> simp [site]

theorem site_second (s t u : ℤ) : site (s, t, u) + Pi.single 2 1 = site (s, t, u + 1) := by
  funext i
  fin_cases i <;> simp [site]

/-- All sites where the angle does not vanish. -/
def body (L l : ℕ) : Finset Site :=
  (Icc (0 : ℤ) L ×ˢ Icc (-(l : ℤ)) l ×ˢ Icc (-(l : ℤ)) l).map ⟨site, site_injective⟩

theorem mem_body {y : Site} : y ∈ body L l ↔ y 0 ∈ Icc (0 : ℤ) L ∧ y 1 ∈ Icc (-(l : ℤ)) l ∧
    y 2 ∈ Icc (-(l : ℤ)) l := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hq
    exact ⟨h₁, Finset.mem_product.mp h₂⟩
  · intro h
    exact Finset.mem_map.mpr ⟨(y 0, y 1, y 2), Finset.mem_product.mpr
      ⟨h.1, Finset.mem_product.mpr h.2⟩, site_surjective y⟩

theorem body_out {y : Site} (hy : y ∉ body L l) :
    ramp L (y 0) * (plate l (y 1) * plate l (y 2)) = 0 := by
  rw [mem_body, not_and_or, not_and_or] at hy
  rcases hy with h | h | h
  · rw [ramp_out h, zero_mul]
  · rw [plate_out h, zero_mul, mul_zero]
  · rw [plate_out h, mul_zero, mul_zero]

/-- The angle of the box. -/
def angle (L l : ℕ) : Site →₀ ℝ :=
  Finsupp.onFinset (body L l) (fun y => ramp L (y 0) * (plate l (y 1) * plate l (y 2)))
    fun _ hy => by_contra fun hn => hy (body_out hn)

theorem angle_out {y : Site} (hy : y ∉ body L l) : angle L l y = 0 := body_out hy

theorem angle_site (s t u : ℤ) :
    angle L l (site (s, t, u)) = ramp L s * (plate l t * plate l u) := rfl

/-- The flux in terms of the bonds on the six faces. -/
theorem flux_faces (hL : 2 ≤ L) {T : SpinSpace 2 →L[ℝ] SpinSpace 2} (β : ℝ)
    (σ : SpinConfiguration 2) :
    let B (i : Fin 3) (s t u : ℤ) := current β T i (site (s, t, u)) σ
    Ward.flux β T (angle L l) σ =
      ∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l,
        (1 / 2 * (B 0 L t u + B 0 (L - 1) t u) - 1 / 2 * (B 0 0 t u + B 0 (-1) t u)) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s * (∑ u ∈ Icc (-(l : ℤ)) l,
        (B 1 s l u - B 1 s (-(l : ℤ) - 1) u)) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s * (∑ t ∈ Icc (-(l : ℤ)) l,
        (B 2 s t l - B 2 s t (-(l : ℤ) - 1))) := by
  intro B
  let I := Icc (-(l : ℤ) - 1) l
  let Q : Finset (ℤ × ℤ × ℤ) := Icc (-1 : ℤ) L ×ˢ I ×ˢ I
  let v (b : Site × Fin 3) : ℝ :=
    (angle L l b.1 - angle L l (b.1 + Pi.single b.2 1)) * current β T b.2 b.1 σ
  have hz (b : Site × Fin 3) (hb : b ∉ (Q.map ⟨site, site_injective⟩) ×ˢ
      (Finset.univ : Finset (Fin 3))) : v b = 0 := by
    obtain ⟨y, i⟩ := b
    have hy : ¬((y 0 ∈ Icc (-1 : ℤ) L) ∧ y 1 ∈ I ∧ y 2 ∈ I) := by
      intro h
      exact hb (Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨(y 0, y 1, y 2),
        Finset.mem_product.mpr ⟨h.1, Finset.mem_product.mpr h.2⟩, site_surjective y⟩,
        Finset.mem_univ i⟩)
    have h₁ : y ∉ body L l := by
      rw [mem_body]
      simp only [I, Finset.mem_Icc] at hy ⊢
      omega
    have h₂ : y + Pi.single i 1 ∉ body L l := by
      rw [mem_body]
      simp only [I, Finset.mem_Icc, Pi.add_apply] at hy ⊢
      fin_cases i <;> simp <;> omega
    change (angle L l y - angle L l (y + Pi.single i 1)) * _ = 0
    rw [angle_out h₁, angle_out h₂, sub_self, zero_mul]
  have hs : Ward.flux β T (angle L l) σ = ∑ i : Fin 3, ∑ q ∈ Q, v (site q, i) := by
    rw [Ward.flux_eq_tsum, tsum_eq_sum hz, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_map _ _ _
  rw [hs, Fin.sum_univ_three]
  simp only [Q, Finset.sum_product]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · have h (s t u : ℤ) : v (site (s, t, u), 0) =
        plate l t * (plate l u * ((ramp L s - ramp L (s + 1)) * B 0 s t u)) := by
      change (angle L l (site (s, t, u)) - angle L l (site (s, t, u) + Pi.single 0 1)) * _ = _
      rw [site_normal, angle_site, angle_site]
      ring
    simp only [h]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [plate_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [plate_sum]
    exact Finset.sum_congr rfl fun u _ => ramp_sum hL fun s => B 0 s t u
  · have h (s t u : ℤ) : v (site (s, t, u), 1) =
        ramp L s * (plate l u * ((plate l t - plate l (t + 1)) * B 1 s t u)) := by
      change (angle L l (site (s, t, u)) - angle L l (site (s, t, u) + Pi.single 1 1)) * _ = _
      rw [site_first, angle_site, angle_site]
      ring
    simp only [h, ← Finset.mul_sum]
    rw [ramp_part]
    refine Finset.sum_congr rfl fun s _ => congrArg (ramp L s * ·) ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [plate_sum]
    exact Finset.sum_congr rfl fun u _ => plate_step l fun t => B 1 s t u
  · have h (s t u : ℤ) : v (site (s, t, u), 2) =
        ramp L s * (plate l t * ((plate l u - plate l (u + 1)) * B 2 s t u)) := by
      change (angle L l (site (s, t, u)) - angle L l (site (s, t, u) + Pi.single 2 1)) * _ = _
      rw [site_second, angle_site, angle_site]
      ring
    simp only [h, ← Finset.mul_sum]
    rw [ramp_part]
    refine Finset.sum_congr rfl fun s _ => congrArg (ramp L s * ·) ?_
    rw [plate_sum]
    exact Finset.sum_congr rfl fun t _ => plate_step l fun u => B 2 s t u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
