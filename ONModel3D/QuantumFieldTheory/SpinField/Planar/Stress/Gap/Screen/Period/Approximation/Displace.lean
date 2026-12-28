module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic

/-!
# Approximation of one bond by weighted translates in the reflection seminorm

A center may move by `128*s` lattice units. The support of each tent extends a further
`s` units, and the incoming bond starts one step earlier. Thus every contributing
bond is a translate by a point of `box (130*s)`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics hiding shift
open Construction

namespace Approximation

open Construction.Displacement
open Shell (mirror mirror_nonneg)

section

open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s R : ℕ} {u : Site}

/-- Incoming and outgoing current at one lattice site. -/
def double (i : Fin 3) (x : Site) : Observable :=
  shift (x - step i) (Flow.atom i) + shift x (Flow.atom i)

/-- Unnormalized tent sum with center `u`. -/
def lump (s : ℕ) (i : Fin 3) (u : Site) : Observable :=
  ∑ x ∈ box s, tent s 0 x • double i (u + x)

theorem atom_box (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3) :
    InBox ν 1 (Flow.atom i) :=
  inBox_bounded ν (Flow.atom_local i).bounded (Flow.atom_local i).depends

private theorem centers (i : Fin 3) (hs : 0 < s) (hu : u ∈ box (128*s))
    {x : Site} (hx : x ∈ box s) :
    u + x - step i ∈ box (130*s) ∧ u + x ∈ box (130*s) := by
  have he := add_mem hu hx
  have ht : -step i ∈ box 1 := by
    rw [mem_box_norm, norm_neg]
    exact mem_box_norm.mp (step_mem i)
  rw [sub_eq_add_neg]
  exact ⟨mem_box_norm.mpr ((mem_box_norm.mp (add_mem he ht)).trans
      (Nat.cast_le.mpr (by omega))),
    mem_box_norm.mpr ((mem_box_norm.mp he).trans (Nat.cast_le.mpr (by omega)))⟩

theorem lump_box (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (hs : 0 < s)
    (hR : 1040*s ≤ R) (hu : u ∈ box (128*s)) : InBox ν R (lump s i u) := by
  refine InBox.sum fun x hx => ?_
  obtain ⟨hl,hr⟩ := centers i hs hu hx
  have h := atom_box ν i
  exact (InBox.enlarge ((h.move hν hl).add (h.move hν hr)) (by omega)).smul _

theorem lump_error (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (hs : 0 < s)
    (hR : 1040*s ≤ R) (hu : u ∈ box (128*s)) :
    mirror ν (lump s i u - mass s • Flow.atom i) R ≤
      mass s * ((3 * rate * (130*s : ℕ) / R) * mirror ν (Flow.atom i) (R/2)) := by
  let diff (v : Site) := shift v (Flow.atom i) - Flow.atom i
  let term (x : Site) := tent s 0 x • (diff (u + x - step i) + diff (u+x))
  have hd (v : Site) (hv : v ∈ box (130*s)) : InBox ν R (diff v) :=
    (((atom_box ν i).move hν hv).enlarge (by omega)).sub
      ((atom_box ν i).enlarge (by omega))
  have he : lump s i u - mass s • Flow.atom i = ∑ x ∈ box s, term x := by
    rw [lump, mass, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [term, diff, double, smul_add, smul_sub, mul_smul, two_smul]
    abel
  have hf (x) (hx : x ∈ box s) : InBox ν R (term x) := by
    obtain ⟨hl,hr⟩ := centers i hs hu hx
    exact ((hd _ hl).add (hd _ hr)).smul _
  rw [he]
  refine (Displacement.sum_le hν hf).trans ?_
  rw [mass, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hl,hr⟩ := centers i hs hu hx
  have hg (v : Site) (hv : v ∈ box (130*s)) :
      mirror ν (diff v) R ≤ (3 * rate * (130*s : ℕ) / R) * mirror ν (Flow.atom i) (R/2) :=
    change_le hν (atom_box ν i) (by omega) (by omega) (by omega) hv
  dsimp only [term]
  rw [Shell.mirror_smul, abs_of_nonneg (tent_nonneg ..)]
  exact (mul_le_mul_of_nonneg_left
    ((Displacement.add_le hν (hd _ hl) (hd _ hr)).trans (add_le_add (hg _ hl) (hg _ hr)))
    (tent_nonneg ..)).trans_eq (by ring)

end

/-! Two approximations need not have the same center. -/

open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ} {X U V : Observable}

def mixed (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (U V : Observable) : ℝ :=
  ∫ σ, U σ * V (σ ∘ axisReflection 2 (2 * R)) ∂ν.toMeasure

theorem polarization (hν : IsFreeBoundaryState betaChi ν)
    (hU : InBox ν R U) (hV : InBox ν R V) :
    mirror ν (U - V) R ^ 2 =
      mirror ν U R ^ 2 + mirror ν V R ^ 2 - 2 * mixed ν R U V := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * R)
  have hp : MeasurePreserving θ ν.toMeasure ν.toMeasure := by
    simpa only [Normal.axis_mirror] using
      (Normal.axis 2).mirror_preserving (Threshold.reflected hν).1 (2 * R)
  have ht (σ : SpinConfiguration 2) : θ (θ σ) = σ := by
    unfold θ
    rw [← Normal.axis_mirror]
    exact funext fun x => congrArg σ ((Normal.axis 2).mirror_involutive (2 * R) x)
  have hu : MemLp (fun σ => U (θ σ)) 2 ν.toMeasure := hU.memLp.comp_measurePreserving hp
  have hv : MemLp (fun σ => V (θ σ)) 2 ν.toMeasure := hV.memLp.comp_measurePreserving hp
  have he : mixed ν R V U = mixed ν R U V := by
    have hi := Transfer.invariant hp (hU.measurable.mul (hV.measurable.comp hp.measurable))
    refine Eq.trans ?_ hi
    refine integral_congr_ae ?_
    filter_upwards with σ
    change V σ * U (θ σ) = U (θ σ) * V (θ (θ σ))
    rw [ht, mul_comm]
  have hd := hU.sub hV
  rw [Shell.mirror_sq hν hd.measurable hd.memLp hd.dependsOn le_rfl,
    Shell.mirror_sq hν hU.measurable hU.memLp hU.dependsOn le_rfl,
    Shell.mirror_sq hν hV.measurable hV.memLp hV.dependsOn le_rfl,
    two_mul (mixed ν R U V)]
  nth_rw 2 [← he]
  unfold mixed
  erw [← integral_add (hU.memLp.integrable_mul hu) (hV.memLp.integrable_mul hv),
    ← integral_add (hU.memLp.integrable_mul hv) (hV.memLp.integrable_mul hu),
    ← integral_sub ((hU.memLp.integrable_mul hu).add (hV.memLp.integrable_mul hv))
      ((hU.memLp.integrable_mul hv).add (hV.memLp.integrable_mul hu))]
  refine integral_congr_ae ?_
  filter_upwards with σ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, θ]
  ring

/-- Two quarter-norm errors leave a fixed fraction of the original squared norm
in the reflected pairing. -/
theorem mixed_lower (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν R X)
    (hU : InBox ν R U) (hV : InBox ν R V)
    (hu : mirror ν (U - X) R ≤ mirror ν X R / 4)
    (hv : mirror ν (V - X) R ≤ mirror ν X R / 4) :
    mirror ν X R ^ 2 / 8 ≤ mixed ν R U V := by
  have h₁ : 3 * mirror ν X R / 4 ≤ mirror ν U R := by
    have he := Displacement.sub_le hν hU (hU.sub hX)
    rw [sub_sub_cancel] at he
    linarith only [he,hu]
  have h₂ : mirror ν (U - V) R ≤ mirror ν X R / 2 := by
    have he := Displacement.sub_le hν (hU.sub hX) (hV.sub hX)
    rw [sub_sub_sub_cancel_right] at he
    linarith only [he,hu,hv]
  have h₃ := pow_le_pow_left₀ (by have := mirror_nonneg ν X R; positivity) h₁ 2
  have h₄ := pow_le_pow_left₀ (mirror_nonneg ..) h₂ 2
  rw [polarization hν hU hV] at h₄
  linarith only [h₃, h₄, sq_nonneg (mirror ν X R), sq_nonneg (mirror ν V R)]

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
