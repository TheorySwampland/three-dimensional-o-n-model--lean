module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region

/-! Pass strong correlations to the full free state in a residual
graph. Only the local two-point lower bound must come from the
untouched neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Weak
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {q : ↥Λ → ℝ}
    {D : Finset ↥Λ} {x y z : Site}

local notation "G" => freeGraph betaChi_pos.le Λ

def points (D : Finset ↥Λ) := D.image Subtype.val

theorem points_mem (hx : x ∈ points D) : x ∈ Λ := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
  exact z.property

theorem in_set (h0 : (0:Site) ∈ Λ) (hx : x ∈ points D) : retract h0 x ∈ D := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  rwa [show retract h0 z.val = z from Subtype.ext (retract_val h0 z.property)]

theorem points_sum {M : Type} [AddCommMonoid M] (h0 : (0:Site) ∈ Λ)
    (D : Finset ↥Λ) (f : ↥Λ → M) : ∑ z ∈ points D, f (retract h0 z) = ∑ x ∈ D, f x := by
  rw [points,Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg f (Subtype.ext (retract_val h0 x.property))

structure Pristine (ν : ProbabilityMeasure (SpinConfiguration 2))
    (q : ↥Λ → ℝ) (D : Finset ↥Λ) : Prop where
  clean : ∀ i ∈ D, q i = 1
  lower : ∀ i ∈ D, ∀ j ∈ D, twoPoint ν (i.val-j.val)/2 ≤ response G q i j

def state (q : ↥Λ → ℝ) (h0 : (0:Site) ∈ Λ) := State.ofGraph G q (retract h0)

theorem strong (hν : IsFreeBoundaryState betaChi ν) (hq : q ≤ 1)
    (p : XY.Charge ↥Λ) : XY.fourier (G).charge ((G).weaken q) p ≤
      Dipole.corr ν (relabel Subtype.val p) := by
  refine le_trans ?_ (Occupation.full hν p)
  rw [← (G).weaken_one,XY.fourier_eq,XY.fourier_eq]
  exact comparison _ ((G).weaken_nonneg q) ((G).weaken_mono hq) _ _ _

theorem pair_full (hν : IsFreeBoundaryState betaChi ν) (hq : q ≤ 1)
    (h0 : (0:Site) ∈ Λ) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    (state q h0).pair x y ≤ twoPoint ν (x-y) := by
  unfold state State.pair State.ofGraph
  refine (strong hν hq _).trans_eq ?_
  rw [map_div,relabel_evaluation,relabel_evaluation,map_div,relabel_evaluation,relabel_evaluation,
    retract_val h0 hx,retract_val h0 hy,Dipole.corr_dipole hν]

theorem visit_full (hν : IsFreeBoundaryState betaChi ν) (hq : q ≤ 1)
    (h0 : (0:Site) ∈ Λ) (hx : x ∈ Λ) (hy : y ∈ Λ) (hz : z ∈ Λ) :
    (state q h0).visit x y z ≤ fourPoint ν x x y z := by
  unfold state State.visit State.ofGraph
  refine (strong hν hq _).trans_eq ?_
  simp only [map_div,map_mul,relabel_evaluation,retract_val h0 hx,
    retract_val h0 hy,retract_val h0 hz,sq]
  rfl

theorem Pristine.interior (h : Pristine ν q D) (hν : IsFreeBoundaryState betaChi ν)
    (hq : q ≤ 1) (h0 : (0:Site) ∈ Λ) : Interior ν (state q h0) (points D) := by
  refine ⟨?_,fun _ hx _ hy => pair_full hν hq h0 (points_mem hx) (points_mem hy),
    fun _ hx _ hy _ hz => visit_full hν hq h0 (points_mem hx) (points_mem hy) (points_mem hz),?_⟩
  · intro x hx y hy
    have hx' := in_set h0 hx
    have hy' := in_set h0 hy
    have he := h.lower _ hx' _ hy'
    rw [retract_val h0 (points_mem hx),retract_val h0 (points_mem hy),
      response,h.clean _ hx',h.clean _ hy',Real.sqrt_one,one_mul,one_mul] at he
    simpa only [state,State.pair,State.ofGraph,map_div,relabel_evaluation] using he
  intro X Y hs u hu v hv
  have hm (L : List Site) (hl : L ⊆ X++Y) : (L.map (retract h0)).map Subtype.val = L := by
    rw [List.map_map]
    refine List.map_congr_left ?_ |>.trans (List.map_id L)
    exact fun x hx => retract_val h0 (points_mem (hs x (hl hx)))
  unfold state State.ofGraph
  refine (strong hν hq _).trans_eq ?_
  simp only [Weak.source,map_mul,map_div,map_pow,relabel_evaluation,relabel_labels,
    hm X (fun _ hz => List.mem_append_left _ hz),hm Y (fun _ hz => List.mem_append_right _ hz),
    retract_val h0 (points_mem hu),retract_val h0 (points_mem hv)]

theorem Pristine.flow (h : Pristine ν q D) (hq : 0 ≤ q)
    (hu : q ≤ 1) (h0 : (0:Site) ∈ Λ) (a : ↥Λ) :
    Flow (clock (retract h0)) (family G q a (retract h0)) (state q h0)
      (points D) a.val (Real.sqrt (q a)) :=
  Relative.flow G hq hu Subtype.val (fun _ hx => retract_val h0 (points_mem hx))
    (Subtype.ext (retract_val h0 a.property)) (fun _ hx => h.clean _ (in_set h0 hx))

theorem mass_points (hq : 0 ≤ q) (h0 : (0:Site) ∈ Λ) (a : ↥Λ) (D : Finset ↥Λ) :
    mass (family G q a (retract h0)) (points D) = ∑ t ∈ D, response G q a t := by
  rw [mass,← points_sum h0 D (fun t => response G q a t)]
  exact Finset.sum_congr rfl fun _ _ => Marked.law_real _ _ _ hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
