module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.White

/-! # A single coordinate of the common height shift

An update adds its signed increment times the sum of windows in
that group. Contributions of the other grid remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


variable {I : Type} {n : ℕ}

def profile (N : Nets) (w : Point 2) (a : Coefficient) : Profile :=
  fun x => Height.Minimum.observe a (Height.point N.k N.D x - w)

def pulseRate (N : Nets) (ν : Grid.Law) (b : Bool) (w : Point 2)
    (S : Finset Site) (i : Nets.Label) : ℝ :=
  if i.1 = b then
    Height.Minimum.slope S (Height.point N.k N.D i.2 - w) /
      boxSum ν (2 * ⌊N.length i.1⌋₊)
  else 0

def derivative (N : Nets) (ν : Grid.Law) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label)
    (A : Finset I) (X : ℝ) (w : Point 2) (S : Fin n → Finset Site)
    (z : Site) (l : Fin n) : ℝ :=
  X * ∑ i ∈ owners N ω j A z, pulseRate N ν b w (S l) (j i)

theorem observe_shifted (S : Fin n → Finset Site) (a : Coefficient)
    (u : Fin n → ℝ) (x : Point 2) :
    Height.Minimum.observe (shifted S a u) x = Height.Minimum.observe a x +
      ∑ i, u i * Height.Minimum.slope (S i) x := by
  simp only [Height.Minimum.observe,Height.Minimum.slope,shifted,add_mul,Finset.sum_mul,
    Finset.sum_add_distrib,Finset.mul_sum,add_assoc]
  rw [add_right_inj,add_right_inj,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split <;> simp

theorem profile_update (N : Nets) (w : Point 2) (S : Fin n → Finset Site) (a : Coefficient)
    (u : Fin n → ℝ) (l : Fin n) (t : ℝ) (x : Site) :
    profile N w (shifted S a (Function.update u l t)) x =
      profile N w (shifted S a u) x + (t - u l) *
        Height.Minimum.slope (S l) (Height.point N.k N.D x - w) := by
  rw [profile,profile,observe_shifted,observe_shifted,add_assoc,add_right_inj,
    ← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.sum_eq_single l]
  · rw [Function.update_self,sub_mul]
  · intro i _ hi
    rw [Function.update_of_ne hi,sub_self]
  · simp

theorem precision_update (N : Nets) (ν : Grid.Law) (ω : Nets.Sample) (b : Bool) (w : Point 2)
    (S : Fin n → Finset Site) (a : Coefficient) (u : Fin n → ℝ) (l : Fin n)
    (t : ℝ) (i : Nets.Label) :
    precision N ν ω b (profile N w (shifted S a (Function.update u l t))) i =
      precision N ν ω b (profile N w (shifted S a u)) i + (t-u l) * pulseRate N ν b w (S l) i := by
  unfold precision Nets.varying pulseRate
  split
  · rw [profile_update,add_div,mul_div_assoc]
  · rw [mul_zero,add_zero]

theorem weight_update (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (X : ℝ) (w : Point 2)
    (S : Fin n → Finset Site) (a : Coefficient) (u : Fin n → ℝ)
    (l : Fin n) (t : ℝ) (z : Site) :
    (whitePanel N ν r ω b j A X
      (profile N w (shifted S a (Function.update u l t)))).weight z =
    (whitePanel N ν r ω b j A X (profile N w (shifted S a u))).weight z +
      (t-u l) * derivative N ν ω b j A X w S z l := by
  simp only [whitePanel,derivative,precision_update,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
