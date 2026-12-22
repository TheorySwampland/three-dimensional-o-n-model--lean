module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit

/-! Compare the time marks at full radii and with the exterior removed. In each case their first moment is a sum of the original planar spin correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Bridge Threshold
open Bridge.Prediction Bridge.Marked
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {o : Site} {R r : ℕ} {a b : ↥Λ} {T Y : Finset ↥Λ}
  {m α : ℝ} {q : ↥Λ → ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open StatisticalMechanics.PhaseDiagram.XY (evaluation extendCharge freeLaw)
open StatisticalMechanics.PhaseDiagram.XY.Current (fourier_inv)
variable {D S : Finset Site}

theorem lifted_points (hs : S ⊆ Λ) : points (observedSites Λ S) = S := by
  ext x
  rw [points,Finset.mem_image]
  exact ⟨fun ⟨i,hi,h⟩ => h ▸ (mem_observedSites _ _ _).mp hi,
    fun h => ⟨⟨x,hs h⟩,(mem_observedSites _ _ _).mpr h,rfl⟩⟩

theorem points_card (T : Finset ↥Λ) : (points T).card = T.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

theorem points_total {M : Type} [AddCommMonoid M] (T : Finset ↥Λ) (f : Site → M) :
    ∑ z ∈ points T, f z = ∑ i ∈ T, f i.val :=
  Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)

theorem points_in (D : Finset ↥Λ) {j : ↥Λ} : j.val ∈ points D ↔ j ∈ D :=
  ⟨fun h => by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact (show i = j from Subtype.ext he) ▸ hi,
    fun h => Finset.mem_image_of_mem _ h⟩

theorem pair_free (a b x : ↥Λ) :
    pairResponse G 1 a b x = fourPoint (freeLaw betaChi Λ) x.val x.val a.val b.val := by
  rw [pairResponse_eq,← fourier_inv,inv_div,sq,Graph.weaken_one,freeGraph_fourPoint]
  simp

theorem pair_restricted (h : D ⊆ Λ) (a b x : ↥Λ) (ha : a.val ∈ D)
    (hb : b.val ∈ D) (hx : x.val ∈ D) :
    pairResponse G (restrictRadii Λ D) a b x =
      fourPoint (freeLaw betaChi D) x.val x.val a.val b.val := by
  let u : ↥D := ⟨a.val,ha⟩
  let v : ↥D := ⟨b.val,hb⟩
  let y : ↥D := ⟨x.val,hx⟩
  let p := evaluation y * evaluation y / (evaluation u * evaluation v)
  have he : evaluation x * evaluation x / (evaluation a * evaluation b) = extendCharge h p := by
    apply DFunLike.ext
    intro t
    rfl
  rw [pairResponse_eq,← fourier_inv,inv_div,sq,he,restricted_fourier _ h p]
  rw [show restrictRadii Λ D a = 1 from ite_eq_left ha,
    show restrictRadii Λ D b = 1 from ite_eq_left hb,
    show restrictRadii Λ D x = 1 from ite_eq_left hx,Real.sqrt_one,one_mul,one_mul,one_mul]
  exact (fourPoint_eq_moment _ y y u v).symm

def first (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Site) (T Y : Finset Site) :=
  ∑ b ∈ T, ∑ y ∈ Y, fourPoint ν y y x b / 2

theorem first_full (a : ↥Λ) (T Y : Finset ↥Λ) :
    Trial.markMass G 1 a T Y = first (freeLaw betaChi Λ) a.val (points T) (points Y) := by
  simp only [first,points_total,Trial.markMass,pair_free]

theorem first_restricted (h : D ⊆ Λ) (ha : a.val ∈ D)
    (ht : points T ⊆ D) (hy : points Y ⊆ D) :
    Trial.markMass G (restrictRadii Λ D) a T Y =
      first (freeLaw betaChi D) a.val (points T) (points Y) := by
  simp only [first,points_total,Trial.markMass]
  exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun x hx =>
    congrArg (· / 2) (pair_restricted h a b x ha (ht ((points_in T).mpr hb)) (hy ((points_in Y).mpr hx)))

theorem first_le (h : D ⊆ Λ) (hq : 0 ≤ q) (hc : ∀ i : ↥Λ, i.val ∈ D → q i = 1)
    (ha : a.val ∈ D) (ht : points T ⊆ D) (hy : points Y ⊆ D) :
    first (freeLaw betaChi D) a.val (points T) (points Y) ≤ Trial.markMass G q a T Y := by
  have he : restrictRadii Λ D ≤ q := by
    intro i
    rw [restrictRadii]
    split
    · exact (hc _ ‹_›).ge
    exact hq i
  rw [← first_restricted h ha ht hy,Trial.markMass,Trial.markMass]
  exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ =>
    div_le_div_of_nonneg_right (pairResponse_mono G (restrict_nonneg _ _) he a b y) zero_le_two

theorem tendsto_first (hν : IsFreeBoundaryState betaChi ν) (x : Site) (T Y : Finset Site) :
    Tendsto (fun V : Finset Site => first (freeLaw betaChi V) x T Y)
      atTop (𝓝 (first ν x T Y)) := by
  rw [StatisticalMechanics.free_unique hν free_at_chi]
  exact tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun y _ =>
    (tendsto_fourPoint betaChi_pos.le (Ω := id) (l := atTop)
      (fun s => eventually_ge_atTop s) y y x b).div_const 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
