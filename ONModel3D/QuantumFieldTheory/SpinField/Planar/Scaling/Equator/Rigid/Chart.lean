module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rotation
public import UniqueCFT.Geometry.Sector.Transfer.Limit
public import UniqueCFT.Geometry.Sector.Transfer.Invert
public import UniqueCFT.Geometry.Sector.Transfer.Tail
public import UniqueCFT.Geometry.Sector.Exhaustion
public import UniqueCFT.Geometry.Sector.OutsideLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-! Physical data used before differentiation. Only compact changes
away from the separating direction are tested in a quadratic sector.
The reciprocal chart acts on the spaces, so the vector is kept fixed
when the logarithmic moment is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open UniqueCFT.Geometry Wedge Sector Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Region := Set Wedge.Point
abbrev Network (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Region → ClosedSubmodule ℝ E

def Covers (U : Region) (V : ℕ → Region) :=
  ∀ p ∈ U, ∃ W : Region, IsOpen W ∧ p ∈ W ∧ ∀ᶠ n in atTop, W ⊆ V n

def CompactCorners (N : Network E) : Prop :=
  ∀ {c t z : ℝ} {A B C D : Profile}, 0 < c → 0 < t → Corners c t z A B C D →
    Trimmed c t z A → Trimmed c t z B → Trimmed c t z C → Trimmed c t z D →
    Ratio (N (sector A t⁻¹)) (N (sector B t⁻¹)) (N (sector C t⁻¹)) (N (sector D t⁻¹))

structure Chart (N : Network E) : Prop where
  mono : Monotone N
  inside {U : Region} {V : ℕ → Region} : IsOpen U → (∀ n, IsOpen (V n)) →
    Covers U V → Approximates (fun n => N (V n)) (N U)
  standard {c t z : ℝ} {F : Profile} : 0 < c → 0 < t → Fits c t z F →
    Standard (N (sector F t⁻¹))
  removes {b : ℝ} {F : Profile} : 0 < b → F ∈ Level.bounded →
    N (sector F b) = N (cone F)
  frame : ∀ m : ℝ, ∃ U : E ≃ₗᵢ[ℂ] E, ∀ {F G : Profile}, FrameChange m F G →
    ∀ x, x ∈ N (cone F) ↔ U x ∈ N (cone G)
  translate : ∃ U : ℝ → E ≃ₗᵢ[ℂ] E,
    (∀ x, Tendsto (fun t => U t x) (𝓝 0) (𝓝 x)) ∧
    ∀ t (F : Profile) x, x ∈ N (cone F) ↔ U t x ∈ N (cone (fun y => F (y - t)))
  corners : CompactCorners N

def height (N : Network E) (x : E) (F : Profile) := form (N (cone F)) x

def Admits (N : Network E) (x : E) (F : Profile) := Endpoint (N (cone F)) x

def Constants (N : Network E) (x : E) : Prop :=
  ∀ c : ℝ, 0 < c → Admits N x (const c)

namespace Chart

variable {N : Network E} (h : Chart N) {x : E} {c t z : ℝ} {A B C D F G : Profile}

include h

theorem between (hf : Admits N x F) (hg : Admits N x G) (hl : F ≤ A) (hu : A ≤ G) :
    Admits N x A :=
  Endpoint.between hg hf (h.mono (cone_anti hu)) (h.mono (cone_anti hl))

theorem anti (hf : Admits N x F) (hg : Admits N x G) (hl : F ≤ G) :
    height N x G ≤ height N x F :=
  Endpoint.mono hg hf (h.mono (cone_anti hl))

theorem band {d : ℝ} (ha : Constants N x) (hc : 0 < c) (hf : ∀ y, F y ∈ Icc c d) :
    Admits N x F :=
  h.between (ha c hc) (ha d (hc.trans_le ((hf 0).1.trans (hf 0).2)))
    (fun y => (hf y).1) (fun y => (hf y).2)

theorem trim_limit (hc : 0 < c) (ht : 0 < t) (hf : Fits c t z F) (a : ℝ) (y : E) :
    Tendsto (fun n => evolution (N (sector (trim c t z n F) t⁻¹)) a y)
      atTop (𝓝 (evolution (N (sector F t⁻¹)) a y)) := by
  have hv : Covers (sector F t⁻¹) (fun n => sector (trim c t z n F) t⁻¹) := by
    intro p hp
    obtain ⟨m, hm⟩ := hf.exists_trim ht hp
    exact ⟨_, isOpen_sector _ _, hm, (eventually_ge_atTop m).mono fun _ hn =>
      sector_anti (hf.trim_anti hn) _⟩
  exact (h.inside (isOpen_sector _ _) (fun n => isOpen_sector _ _) hv).motion_limit
    (fun n => h.mono (sector_anti (hf.trim_le n) _))
    (fun n => h.standard hc ht (hf.trimmed n)) (h.standard hc ht hf) a y

theorem ratio (hc : 0 < c) (ht : 0 < t) (k : Corners c t z A B C D) :
    Ratio (N (sector A t⁻¹)) (N (sector B t⁻¹)) (N (sector C t⁻¹)) (N (sector D t⁻¹)) :=
  ratio_limit (P := fun n => N (sector (trim c t z n A) t⁻¹))
    (Q := fun n => N (sector (trim c t z n B) t⁻¹))
    (R := fun n => N (sector (trim c t z n C) t⁻¹))
    (T := fun n => N (sector (trim c t z n D) t⁻¹))
    (fun n => h.corners hc ht (k.trimmed n)
      (trim_compact ..) (trim_compact ..) (trim_compact ..) (trim_compact ..))
    (h.trim_limit hc ht k.fit11) (h.trim_limit hc ht k.fit01)
    (h.trim_limit hc ht k.fit10) (h.trim_limit hc ht k.fit00)

theorem scalar (hc : 0 < c) (ht : 0 < t) (k : Transfer.EitherCorners c t z A B C D)
    (ha : Endpoint (N (sector A t⁻¹)) x) (hb : Endpoint (N (sector B t⁻¹)) x)
    (hp : Endpoint (N (sector C t⁻¹)) x) (hd : Endpoint (N (sector D t⁻¹)) x) :
    form (N (sector A t⁻¹)) x + form (N (sector D t⁻¹)) x =
      form (N (sector B t⁻¹)) x + form (N (sector C t⁻¹)) x := by
  rcases k with k | k
  · exact (h.ratio hc ht k).scalar ha hb hp hd
  · exact ((h.ratio hc ht k).scalar ha hp hb hd).trans (add_comm _ _)

theorem pull {m : ℝ} {P Q R T : Profile} (k : Ratio (N (cone A)) (N (cone B))
    (N (cone C)) (N (cone D))) (ea : FrameChange m P A) (eb : FrameChange m Q B)
    (ec : FrameChange m R C) (ed : FrameChange m T D)
    (ha : Admits N x P) (hb : Admits N x Q) (hp : Admits N x R) (hd : Admits N x T) :
    height N x P + height N x T = height N x Q + height N x R := by
  obtain ⟨_, hv⟩ := h.frame m
  exact (k.pull (Endpoint.standard ha) (Endpoint.standard hb) (Endpoint.standard hp)
    (Endpoint.standard hd) (hv ea) (hv eb) (hv ec) (hv ed)).scalar ha hb hp hd

theorem reframe {m : ℝ} {P Q R T : Profile}
    (hc : 0 < c) (ht : 0 < t) (k : Transfer.EitherCorners c t z A B C D)
    (ea : FrameChange m P A) (eb : FrameChange m Q B)
    (ec : FrameChange m R C) (ed : FrameChange m T D)
    (ua : sector A t⁻¹ = cone A) (ub : sector B t⁻¹ = cone B)
    (uc : sector C t⁻¹ = cone C) (ud : sector D t⁻¹ = cone D)
    (ha : Admits N x P) (hb : Admits N x Q) (hp : Admits N x R) (hd : Admits N x T) :
    height N x P + height N x T = height N x Q + height N x R := by
  rcases k with k | k
  · have hr := h.ratio hc ht k
    rw [ua, ub, uc, ud] at hr
    exact h.pull hr ea eb ec ed ha hb hp hd
  · have hr := h.ratio hc ht k
    rw [ua, ub, uc, ud] at hr
    exact (h.pull hr ea ec eb ed ha hp hb hd).trans (add_comm _ _)

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
