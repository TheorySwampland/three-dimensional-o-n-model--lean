module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Inversion

/-!
# Differences of a reading and its translate

Each difference by a displacement of the size of the support gains one
power of the ratio of the support radius to the mirror distance.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s t c j k : ℕ}
  {ζ : Site} {D E : ℝ}

/-- Half the difference between a reading and its translate. -/
def recede (ζ : Site) (Y : Observable) : Observable := (1 / 2 : ℝ) • (Y - shift ζ Y)

/-- Half the sum of a reading and its translate. -/
def between (ζ : Site) (Y : Observable) : Observable := (1 / 2 : ℝ) • (Y + shift ζ Y)

theorem split (ζ : Site) (X : Observable) :
    X = between ζ X + (recede ζ (between ζ X) + (recede ζ (recede ζ (between ζ X)) +
      recede ζ (recede ζ (recede ζ X)))) := by
  have hs (Y : Observable) (σ : SpinConfiguration 2) :
      shift ζ Y σ = Y (QFTInfra.LatticeMaximalCorrelation.translate ζ σ) := rfl
  funext σ
  simp only [recede, between, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hs, smul_eq_mul]
  ring

theorem recede_local (hν : IsFreeBoundaryState betaChi ν) (hY : InBox ν t Y)
    (hζ : ζ ∈ box r) : InBox ν (t + r) (recede ζ Y) :=
  ((hY.enlarge (Nat.le_add_right t r)).sub (hY.move hν hζ)).smul _

theorem recede_mirror (hν : IsFreeBoundaryState betaChi ν) (hY : InBox ν t Y)
    (hζ : ζ ∈ box r) (ht : 8 * t ≤ s) (hr : 8 * r ≤ s) (hs : 0 < s) :
    mirror ν (recede ζ Y) s ≤ 3 * rate * r / s * mirror ν Y (s / 2) := by
  have h := average_error (S := {ζ}) (f := id) hν hY ht hr hs (Finset.singleton_nonempty ζ)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hζ)
  have he : Displacement.average {ζ} id Y = shift ζ Y := by
    rw [Displacement.average.eq_def, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_smul]
    rfl
  rw [he] at h
  rw [recede, Shell.mirror_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_of_le_one_left (mirror_nonneg ..) (by norm_num)).trans h

/-- A power of the ratio of radii, from a fixed multiple of the small radius on. -/
def Decays (ν : ProbabilityMeasure (SpinConfiguration 2)) (r j k : ℕ) (E : ℝ)
    (Y : Observable) : Prop :=
  ∀ h : ℕ, k * r ≤ h → (h : ℝ) ^ j * mirror ν Y h ≤ E * (r : ℝ) ^ j

theorem Decays.recede (h : Decays ν r j k E Y) (hν : IsFreeBoundaryState betaChi ν)
    (hY : InBox ν (c * r) Y) (hζ : ζ ∈ box r) (hr : 0 < r) (hk : 8 * c ≤ k) (hk' : 8 ≤ k) :
    Decays ν r (j + 1) (4 * k) (3 * rate * 3 ^ j * E) (recede ζ Y) := by
  intro s hs
  have h₁ : 8 * r ≤ k * r := Nat.mul_le_mul_right r hk'
  have h₂ : 8 * (c * r) ≤ k * r := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right r hk
  rw [Nat.mul_assoc] at hs
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hm := recede_mirror hν hY hζ (by omega : 8 * (c * r) ≤ s) (by omega) (by omega)
  have hh := h (s / 2) (by omega)
  have hp := mirror_nonneg ν Y (s / 2)
  have hq := rate_pos
  have hle : (s : ℝ) ≤ 3 * ((s / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 3 * (s / 2))
  calc
    _ ≤ (s : ℝ) ^ (j + 1) * (3 * rate * r / s * mirror ν Y (s / 2)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 3 * rate * r * ((s : ℝ) ^ j * mirror ν Y (s / 2)) := by
      rw [pow_succ]
      field_simp
    _ ≤ 3 * rate * r * ((3 * ((s / 2 : ℕ) : ℝ)) ^ j * mirror ν Y (s / 2)) := by gcongr
    _ = 3 * rate * r * 3 ^ j * (((s / 2 : ℕ) : ℝ) ^ j * mirror ν Y (s / 2)) := by
      rw [mul_pow]
      ring
    _ ≤ 3 * rate * r * 3 ^ j * (E * (r : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem Decays.lower (h : Decays ν r (j + 1) k E Y) (hE : 0 ≤ E) (hr : 0 < r) (hk : 1 ≤ k) :
    Decays ν r j k E Y := by
  intro s hs
  have hrs : r ≤ s := (Nat.le_mul_of_pos_left r hk).trans hs
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hr.trans_le hrs
  have hh := h s hs
  refine le_of_mul_le_mul_left ?_ hs₀
  calc
    _ = (s : ℝ) ^ (j + 1) * mirror ν Y s := by ring
    _ ≤ _ := hh
    _ = r * (E * (r : ℝ) ^ j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hrs) (by positivity)

theorem Decays.mono (h : Decays ν r j k E Y) {l : ℕ} (hl : k ≤ l) : Decays ν r j l E Y :=
  fun s hs => h s ((Nat.mul_le_mul_right r hl).trans hs)

theorem Decays.add (h : Decays ν r j k D X) (h' : Decays ν r j k E Y)
    (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν (k * r) X) (hY : InBox ν (k * r) Y) :
    Decays ν r j k (D + E) (X + Y) := by
  intro s hs
  have ha := mul_le_mul_of_nonneg_left (add_le hν (hX.enlarge hs) (hY.enlarge hs))
    (by positivity : 0 ≤ (s : ℝ) ^ j)
  linarith only [ha, h s hs, h' s hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
