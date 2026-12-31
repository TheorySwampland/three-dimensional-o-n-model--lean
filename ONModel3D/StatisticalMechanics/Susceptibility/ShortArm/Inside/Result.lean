module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Inside.Compare
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Marginal
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm.Bound

/-! From two-point bounds to the internal one-arm test in a free
auxiliary graph. The input power and the scale threshold are fixed
before choosing the radius, the wiring, or the starting point. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Inside

open Filter
open ExternalField (Profile)
open LeeYang (mean)
open PhaseDiagram.Decay.Radial (rad)
open ShortArm.Flag (axis conn test)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N}

open Classical in
theorem pair_le {r : ℕ} {K : Type} [Fintype K] {w : Profile N} {J : K → ↥(box r) → ℝ}
    (hβ : 0 ≤ β) (hw : Wire.Data β a j h r w J) (x y : ↥(box r)) :
    mean (Wire.action β a (box r) w J) (fun σ =>
      |axis a σ x.val| * |axis a σ y.val| *
        test β a (box r) (fun A => if conn A x.val y.val then 1 else 0) σ) ≤
      Wire.pair (Wire.action β a (box r) w J) a x y :=
  Inside.compare hβ (Auxiliary.wire_continuous β a (box r) w J) a id x y
    (fun A _ => Ferromagnet.flag_nonneg hβ hw.empty hw.nonneg A x y)

theorem reach_le (hβ : 0 ≤ β) (a : Fin N) (P : ℕ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ x : ↥(box r), rad x.val + n ≤ r →
      ∀ {K : Type} [Fintype K] {j : Fin N} {h : ℝ} {w : Profile N} {J : K → ↥(box r) → ℝ},
        Wire.Data β a j h r w J →
        (∀ y ∈ Wire.face r, Wire.pair (Wire.action β a (box r) w J) a x y ≤ 1/(n:ℝ)^M) →
        mean (Wire.action β a (box r) w J) (Flag.reach β a r x.val) ≤ 1/(n:ℝ)^P := by
  refine ⟨Reference.Arm.pairPower P, ?_⟩
  filter_upwards [eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (12 * β + 1)]
    with n hn hC r _ hr x hx K _ j h w J hw hp
  refine Reference.Arm.bound (a := a) hβ hn hC hr hx
    (Auxiliary.wire_continuous β a (box r) w J) id ?_
  intro y hy
  obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
  let z : ↥(box r) := ⟨y,hy⟩
  have hz : z ∈ Wire.face r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  exact (pair_le hβ hw x z).trans (hp z hz)

theorem of_pairs (hβ : 0 ≤ β) (hp : Transfer.Pairs β a j h) : Transfer.Reach β a j h := by
  intro P
  obtain ⟨M,hM⟩ := reach_le hβ a P
  filter_upwards [hM, hp M] with n hr hn r hl hu K _ w J hw x hx
  exact hr r hl hu x hx hw (hn r hl hu K w J hw x hx)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Inside
