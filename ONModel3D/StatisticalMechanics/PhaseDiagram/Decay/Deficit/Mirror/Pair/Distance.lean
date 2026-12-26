module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Strong.Sum

/-! Tangent distance and relative coordinates for a pair of ordinary labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Estimate Resample
variable {τ : ℝ} {t : ℕ}

variable {a e : Tag f n}

def distance (a e : Tag f n) (ξ : Tag f n → Site) :=
  max (ξ a 1 - ξ e 1).natAbs (ξ a 2 - ξ e 2).natAbs

def offset (a e : Tag f n) (ξ : Tag f n → Site) : Site :=
  ![ξ e 0, ξ e 1 - ξ a 1, ξ e 2 - ξ a 2]

theorem direction (a e : Tag f n) (ξ : Tag f n → Site) :
    ∃ c : Fin 3, c ≠ 0 ∧ (distance a e ξ:ℤ) = |ξ a c - ξ e c| := by
  rw [distance]
  rcases le_total (ξ a 1 - ξ e 1).natAbs (ξ a 2 - ξ e 2).natAbs with h | h
  · exact ⟨2,by decide,by rw [max_eq_right h,Int.natCast_natAbs]⟩
  · exact ⟨1,by decide,by rw [max_eq_left h,Int.natCast_natAbs]⟩

theorem tangent {x : Site} {h u : ℕ} (hx : x ∈ Box.grid h u)
    (c : Fin 3) (hc : c ≠ 0) : |x c| ≤ (u:ℤ) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.1 hx
  rw [abs_le]
  have hl := h₁ c
  have hr := h₂ c
  fin_cases c <;> simp_all

theorem distance_le (hs : Rough.Scales g W R s)
    (hξ : ξ ∈ grids A R W D) (ha : a ∈ D) (he : e ∈ D) :
    (distance a e ξ:ℝ)+1 ≤ 7*(R/W:ℝ) := by
  obtain ⟨c,hc,hd⟩ := direction a e ξ
  have hh := (mem_sample.1 hξ).1
  have ha' := abs_le.1 (tangent (hh a ha) c hc)
  have he' := abs_le.1 (tangent (hh e he) c hc)
  have hu : (distance a e ξ:ℤ) ≤ 2*Box.span R W := by
    rw [hd,abs_le]
    omega
  have hu' : (distance a e ξ:ℝ) ≤ 2*Box.span R W := by exact_mod_cast hu
  linarith [Box.span_bound hs.w_one hs.le, hs.ratio]

theorem offset_mem (he : e ∈ D) (ho : e ∉ A.except n)
    (hξ : ξ ∈ grids A R W D) (hd : distance a e ξ = t) :
    offset a e ξ ∈ Box.grid 2 t := by
  have hv := (mem_sample.1 hξ).1 e he
  rw [grid,Box.height,ite_eq_right ho] at hv
  have h₁ := (mem_Icc.1 hv).1 0
  have h₂ := (mem_Icc.1 hv).2 0
  have h₃ : |ξ a 1 - ξ e 1| ≤ (t:ℤ) := by
    rw [← hd,distance,← Int.natCast_natAbs]
    exact Int.ofNat_le.2 (le_max_left _ _)
  have h₄ : |ξ a 2 - ξ e 2| ≤ (t:ℤ) := by
    rw [← hd,distance,← Int.natCast_natAbs]
    exact Int.ofNat_le.2 (le_max_right _ _)
  have := abs_le.1 h₃
  have := abs_le.1 h₄
  apply mem_Icc.2
  constructor <;> intro c <;> fin_cases c <;> simp [offset] at h₁ h₂ ⊢ <;> omega

theorem offset_injective {η : Tag f n → Site}
    (hξ : ξ ∈ grids A R W {a,e}) (hη : η ∈ grids A R W {a,e})
    (hh : (ξ a,offset a e ξ) = (η a,offset a e η)) : ξ = η := by
  obtain ⟨ha,he⟩ := Prod.mk.inj hh
  have ht : ξ e = η e := by
    funext c
    have hd := congrFun he c
    fin_cases c <;> simp [offset,ha] at hd ⊢ <;> exact hd
  funext i
  by_cases hi : i ∈ ({a,e} : Finset (Tag f n))
  · rcases mem_insert.1 hi with rfl | hi
    · exact ha
    · rw [mem_singleton.1 hi,ht]
  · rw [(mem_sample.1 hξ).2 _ hi,(mem_sample.1 hη).2 _ hi]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair
end
