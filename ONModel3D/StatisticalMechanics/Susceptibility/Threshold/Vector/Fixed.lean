module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Arm
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Update
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Color
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Arm
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Weight

/-! At fixed integer ratio the spherical prediction norm tends to the
norm of the identified radial state. The full spin correlation used in
the lattice weight contributes its fixed-ratio limit separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open Uniqueness.Rank.Radial.Wall
open Planar.Recovery.Layer.Match.Sphere (unit)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Dose.Leg
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_boundary)
open PhaseDiagram Filter MeasureTheory
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u s : ℕ → ℕ} {p : Ultrafilter ℕ} {M : ℝ} {n : ℕ}
    {X : ℕ → Bond.Observable} {x : Read.space Q (dimension f Q)}

def quotient (ν : Bond.State) (X : Bond.Observable) (s : ℕ) (j : Fin 3) (b : Bool)
    (a : ℝ) (k : Fin 2) (n : ℕ) :=
  Projection.D ν (Pairing.arm ν X j s b a k) ((n*s:ℕ):ℝ) /
    Direction.weight ν b s (n*s)

theorem fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hu : ∀ i, u i = 2*s i) (hs : Tendsto s (p : Filter ℕ) atTop)
    (hx : ∀ᶠ i in p, DependsOn (X i) (box (s i/8) : Set Site))
    (hv : ∀ᶠ i in p, Unit.Scalar (X i))
    (ho : Atomic.Observed ν hS f Q (dimension f Q) h.pos p unit X x)
    (hn : 128 ≤ n) (j : Fin 3) (d c : ℝ) (b : Bool) (k : Fin 2)
    (hfix : flip (normalizedKernel Q) (dimension f Q) (pair j).1 x = x)
    (hX : ∀ᶠ i in p, Direction.moment ν 8 (Determinant.predict betaChi
      (box (s i/4-1)) (X i - coefficient (dimension f Q) d c b • 1)) ≤ M) :
    Tendsto (fun i => quotient ν (X i) (s i) j b (coefficient (dimension f Q) d c b) k n)
      (p : Filter ℕ) (𝓝 (rate (residual j x d c b) b n)) := by
  have he : ν = XY.freeState betaChi := free_unique hν free_boundary
  subst ν
  have hn' : 0 < n := by omega
  have hn'' : (128:ℝ) ≤ n := by exact_mod_cast hn
  let t : Spacing := ⟨2*(n:ℝ),mul_pos zero_lt_two (Nat.cast_pos.mpr hn')⟩
  have ht : 256 ≤ t.val := by change 256 ≤ 2*(n:ℝ); linarith only [hn'']
  have ht' : ∃ m : ℕ, (m:ℝ) = t.val := ⟨2*n,by rw [Nat.cast_mul,Nat.cast_ofNat]⟩
  have ha := arm hν hS hf hQ h hk hu hs hx ho (t := t) (by linarith only [ht]) j d c b hfix hX
  obtain ⟨hd,hb⟩ := Transfer.support_fourth hs hx hX j b 0
  have hu' (i) : 2*(u i:ℝ) = 4*(s i:ℝ) := by rw [hu i,Nat.cast_mul,Nat.cast_ofNat]; ring
  have hr := Atomic.norm_predict hν hS hf hQ h hk ht ht' ha
    (by simpa only [hu'] using hd) hb hu
  have ht'' : (ratio t).val = 2/(n:ℝ) := by
    change 4/(2*(n:ℝ)) = 2/(n:ℝ)
    ring
  rw [ht''] at hr
  have hw := (Kelvin.weight hν hS hf hQ h hu b n hn').mono_left hk
  refine (hr.div hw (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn') _).ne').congr' ?_
  filter_upwards [hv] with i hi
  have heq : Bond.width t.val (u i) = ((n*s i:ℕ):ℝ) := by
    rw [Bond.width,hu i,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    change 2*(n:ℝ) * (2*s i) / 4 = (n:ℝ)*s i
    ring
  dsimp only [quotient,Pi.div_apply]
  rw [heq,Atomic.arm_color hν hi j (s i) b _ k]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
