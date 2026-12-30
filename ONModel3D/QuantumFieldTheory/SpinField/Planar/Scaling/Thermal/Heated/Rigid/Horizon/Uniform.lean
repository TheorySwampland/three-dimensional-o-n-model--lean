module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Packet

/-! Uniform mirror bounds over each compact range of aspect ratios
suffice before taking the outer radius to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage prediction)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

open Stress.Fixed.Shell (mirror)

namespace Scale

variable (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    {ι : Type} [Fintype ι] {w : ι → Word} {c : ι → ℝ}
    {x : ∀ j, ℕ → Fin (w j).length → Site}

variable {X : ℕ → Observable}

def Decays (X : ℕ → Observable) (q : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, ∀ᶠ i in atTop, ∀ H : ℕ, 4*m.u i ≤ H → H ≤ L*m.u i →
    ((H:ℝ)/m.u i)^q * mirror (m.law i) (X i) H ≤ B

theorem compact_mirror {L : ℕ} {B : ℝ} {q : ℕ}
    (h : ∀ (v H : ℕ → ℕ), StrictMono v → (∀ i, 4*m.u (v i) ≤ H i) →
      ∀ t ∈ Set.Icc (4:ℝ) L, Tendsto (fun i => (H i:ℝ)/m.u (v i)) atTop (𝓝 t) →
      ∀ᶠ i in atTop, ((H i:ℝ)/m.u (v i))^q * mirror (m.law (v i)) (X (v i)) (H i) ≤ B) :
    ∀ᶠ i in atTop, ∀ H : ℕ, 4*m.u i ≤ H → H ≤ L*m.u i →
      ((H:ℝ)/m.u i)^q * mirror (m.law i) (X i) H ≤ B := by
  by_contra hb
  obtain ⟨k,hk,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hb)
  push Not at hbad
  obtain ⟨j,_,hj⟩ := strictMono_subseq_of_tendsto_atTop hk
  choose H h₁ h₂ h₃ using fun i => hbad (j i)
  let y i : ℝ := (H i:ℝ)/m.u (k (j i))
  have hy (i) : y i ∈ Set.Icc (4:ℝ) L := by
    have hu : (0:ℝ) < m.u (k (j i)) := Nat.cast_pos.mpr (m.pos _)
    exact ⟨(le_div_iff₀ hu).mpr (by exact_mod_cast h₁ i),
      (div_le_iff₀ hu).mpr (by exact_mod_cast h₂ i)⟩
  obtain ⟨t,ht,a,ha,hl⟩ := isCompact_Icc.tendsto_subseq hy
  obtain ⟨i,hi⟩ := (h _ (H ∘ a) (hj.comp ha) (fun i => h₁ _) t ht hl).exists
  exact (h₃ (a i)).not_ge hi

theorem packet_decay {q : ℕ} (hx : ∀ j, m.Tracks (w j) (x j))
    (hd : ∃ C : ℝ, ∀ h : ℝ, 2 ≤ h → h^((2:ℝ)*q) * |reflect r.K w c h| ≤ C) :
    m.Decays (m.packet r w c x) q := by
  obtain ⟨C,hC⟩ := hd
  refine ⟨Real.sqrt C + 1,by positivity,fun L => m.compact_mirror ?_⟩
  intro v H hv _ t ht hl
  have h₂ : 2 ≤ t := le_trans (by norm_num : (2:ℝ) ≤ 4) ht.1
  have ht' : 0 < t := zero_lt_two.trans_le h₂
  have h₁ : t^(2*(q:ℝ)) = (t^q)^2 := by
    rw [mul_comm (2:ℝ),Real.rpow_mul ht'.le,Real.rpow_two,Real.rpow_natCast]
  have he : t^q * Real.sqrt (reflect r.K w c t) ≤ Real.sqrt C := by
    have hh := hC t h₂
    rw [h₁] at hh
    have hj := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (le_abs_self _)
      (sq_nonneg (t^q))).trans hh)
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at hj
  exact ((hl.pow q).mul (m.mirror_limit r (c := c) hv h₂ hl hx)).eventually_le_const
    (he.trans_lt (lt_add_one _))

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
