module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement

/-! A uniformly bounded weak lattice row can be paired against a strong
magnetic test at the same lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

theorem weak_strong {l : Filter ℕ} {x y : ℕ → Vector ν}
    (hx : Weak hS f hu l x v) (hy : StrongOn hS f hu l y w)
    (hb : ∀ᶠ i in l, ‖x i‖ ≤ K) :
    Tendsto (fun i => ⟪x i,y i⟫_ℝ) l (𝓝 ⟪v,w⟫_ℝ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  let B := |K|+‖v‖+1
  have hB : 0 < B := by unfold B; positivity
  have h₁ : K ≤ B := by unfold B; linarith only [le_abs_self K,norm_nonneg v]
  have h₂ : ‖v‖ ≤ B := by unfold B; linarith only [abs_nonneg K]
  obtain ⟨F,hF,hF'⟩ := hy _ (div_pos he hB)
  filter_upwards [hb,hF',Metric.tendsto_nhds.mp (hx F) _ he] with i hi hj hk
  let z := Thermal.Bond.read ν hS f (reciprocal (u i) (hu i)) F
  have hh : dist ⟪x i,y i⟫_ℝ ⟪x i,z⟫_ℝ < ε/3 := by
    rw [Real.dist_eq,← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans_lt
      ((mul_le_mul_of_nonneg_right (hi.trans h₁) (norm_nonneg _)).trans_lt
        ((lt_div_iff₀' hB).mp hj))
  have hh' : dist ⟪v,probe Q F⟫_ℝ ⟪v,w⟫_ℝ < ε/3 := by
    rw [dist_comm,Real.dist_eq,← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans_lt
      ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans_lt
        ((lt_div_iff₀' hB).mp hF))
  exact (dist_triangle4 _ ⟪x i,z⟫_ℝ ⟪v,probe Q F⟫_ℝ _).trans_lt
    ((add_lt_add (add_lt_add hh hk) hh').trans_eq (by ring))

theorem Origin.strong {y : ℕ → Vector ν}
    (hν : IsFreeBoundaryState betaChi ν) (hk : (p : Filter ℕ) ≤ atTop)
    (h : Realizes ν S f u Q) (ht : s.val ≤ 1)
    (hw : Origin ν hS f h.pos p s w)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    (hy : Thermal.Bond.Strong hS f h.pos y v) :
    Tendsto (fun i => ⟪innerWall ν s (u i),y i⟫_ℝ) (p : Filter ℕ) (𝓝 ⟪w,v⟫_ℝ) := by
  have hp : 0 < s.val/8 := div_pos s.property (by norm_num)
  have hh := Dual.relative hν (h.strict.tendsto_atTop.mono_left hk) hm hp
    (by linarith only [ht])
  exact weak_strong hw (Barrier.Compact.from_strong hk hy)
    (hh.mono fun i hi => (innerWall_norm hν s (u i)).trans_le hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
