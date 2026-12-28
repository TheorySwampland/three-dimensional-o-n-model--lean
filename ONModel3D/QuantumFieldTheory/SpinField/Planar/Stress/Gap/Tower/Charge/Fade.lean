module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Fade.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Fade.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Mirror

/-! An invisible insertion stays invisible under a shell flux.
After translating the distinguished point to the origin, its joint
magnetic kernel vanishes on the entire open configuration space.
The magnetic local actions are therefore zero. The total charge
then makes the flux at the distinguished point vanish as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

namespace Fade

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ → ℕ} {m : ℕ} {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {σ : Fin 2 → ι} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {i : ι} {y : Config 2 m}

open Tier.Ward (Velocity)
open Visitor.Global (window scaled)
open WardFlux.Single (localAction)

theorem translated (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hi : (Y i).Invisible ν (magneticTests z)) (l : Fin m → Fin 2)
    {w : Config 2 (m+1)} (hw : Function.Injective w) :
    H (m+1) (Fin.cons i (σ ∘ l)) w = 0 := by
  let y := fun a : Fin m => w a.succ + -w 0
  have he : withCenter y = fun a => w a + -w 0 := by
    funext a
    cases a using Fin.cases <;> simp [withCenter,y]
  have hy : Function.Injective (withCenter y) := by
    rw [he]
    exact fun _ _ h => hw (add_right_cancel h)
  rw [← hH.offset hν hn _ hw (-w 0),← he]
  exact centered hn hH hσ hi l hy

theorem local_zero (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hi : (Y i).Invisible ν (magneticTests z)) (l : Fin m → Fin 2)
    {w : Config 2 (m+1)} (hw : Function.Injective w) (v : Velocity) (a : Fin (m+1)) :
    localAction Δ (H (m+1) (Fin.cons i (σ ∘ l))) w v.field a = 0 := by
  have he : H (m+1) (Fin.cons i (σ ∘ l)) =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(isOpen_injective_config (m+1)).eventually_mem (x := w) hw] with x hx
    exact translated hν hn hH hσ hi l hx
  rw [localAction,he.fderiv_eq,he.eq_of_nhds]
  simp

theorem charge_zero (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hTotal : Total H τ) (hMag : Magnetic H τ σ Δ)
    (hi : (Y i).Invisible ν (magneticTests z)) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) (v : Velocity)
    {g : Point 2 → ℝ} (hg : Isolates (withCenter y) 0 g) :
    charge H τ (Fin.cons i (σ ∘ l)) (withCenter y) v.field g = 0 := by
  have hx (a : Fin m) : ∃ f, Isolates (withCenter y) a.succ f := by
    obtain ⟨r,hr⟩ := (isolated_small hy a.succ).exists
    exact ⟨_,hr⟩
  choose f hf using hx
  have hall (a : Fin (m+1)) : Isolates (withCenter y) a
      ((Fin.cons g f : Fin (m+1) → Point 2 → ℝ) a) := by
    cases a using Fin.cases
    · simpa only [Fin.cons_zero] using hg
    · rename_i b
      simpa only [Fin.cons_succ] using hf b
  have hz (a : Fin m) :
      charge H τ (Fin.cons i (σ ∘ l)) (withCenter y) v.field (f a) = 0 :=
    (hMag (Fin.cons i (σ ∘ l)) a.succ (l a) (by simp) hy v.smooth v.killing
      (hf a).smooth (hf a).compact (hf a).here (hf a).there).trans
      (local_zero hν hn hH hσ hi l hy v _)
  have hsum := hTotal.sum hH (Fin.cons i (σ ∘ l)) hy v hall
  simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hz,
    Finset.sum_const_zero,add_zero] using hsum

theorem result_zero (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hTotal : Total H τ) (hMag : Magnetic H τ σ Δ)
    (hi : (Y i).Invisible ν (magneticTests z)) (v : Velocity) {t : ℝ} (ht : 0 < t)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y))
    (hfar : ∀ a, 4 * t < ‖y a‖) :
    Flux.result H i τ (weight v.field Visitor.cutoff) v.degree t (σ ∘ l) y = 0 := by
  have hv : ∀ q : ℝ, 0 < q → ∀ x, v.field (q • x) = q ^ v.degree • v.field x :=
    fun q _ x => v.homogeneous q x
  rw [← charge_result H τ i (σ ∘ l) y ht hv]
  refine charge_zero hν hn hH hσ hTotal hMag hi l hy v ?_
  have hsep (a : Fin (m+1)) (ha : a ≠ 0) :
      2 * t < radius (withCenter y a - withCenter y 0) := by
    cases a using Fin.cases with
    | zero => exact (ha rfl).elim
    | succ a =>
      rw [withCenter,Fin.cons_succ,Fin.cons_zero,sub_zero]
      exact lt_of_lt_of_le (by linarith only [hfar a,ht] : 2*t < ‖y a‖)
        (Collision.norm_le_radius _)
  exact isolated 0 ht hsep

theorem zeroAway (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hTotal : Total H τ) (hMag : Magnetic H τ σ Δ)
    (hi : (Y i).Invisible ν (magneticTests z)) (v : Velocity) :
    ZeroAway ν z n (Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree) := by
  intro t ht β hβ m l y hy hfar x hx
  let Y' := fun a => (Y a).along hβ
  have hσ' (c) : (Y' (σ c)).X = (PointSource.spin z (n ∘ β) c).X :=
    congrArg (fun f => f ∘ β) (hσ c)
  have hy' : Function.Injective y := (Fin.cons_injective_iff.mp hy).2
  have hA := (weight_continuous v.smooth.continuous).continuousOn (s := Visitor.unitShell)
  have hh := Flux.single_limit (hn.comp hβ) (hH.along hβ) ht hA v.degree
    i τ (σ ∘ l) (x := x) hx hy' hfar
  rw [result_zero hν hn hH hσ hTotal hMag hi v ht l hy hfar] at hh
  exact hh.congr fun j => product_pairing hσ' l (x j)
    (Flux.F Y' i τ (weight v.field Visitor.cutoff) v.degree t j) j

end Fade

open Tier.Ward (Velocity)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ → ℕ} {m : ℕ} {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {σ : Fin 2 → ι} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {i : ι} {y : Config 2 m}

/-- The shell action of a homogeneous conformal velocity preserves
invisibility, uniformly over every finite band of magnetic tests. -/
theorem fades (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hTotal : Total H τ) (hMag : Magnetic H τ σ Δ)
    (hi : (Y i).Invisible ν (magneticTests z)) (v : Velocity) :
    Fades ν (magneticTests z) n (Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree) :=
  (Fade.zeroAway hν hn hH hσ hTotal hMag hi v).fades hν hS h hn

/-- The joint kernel can depend on the extracted subsequence. The
separation from the test points fixes the allowed size of the annulus
before that extraction. -/
theorem fades_of_subsequence
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hsub : ∀ φ : ℕ → ℕ, ∀ hφ : StrictMono φ, ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ,
      ∃ H : PointSource.Collection ι,
        PointSource.Joint ν (fun a => (Y a).along (hφ.comp hψ).tendsto_atTop) H ∧
          Total H τ ∧ Magnetic H τ σ Δ)
    (hi : (Y i).Invisible ν (magneticTests z)) (v : Velocity) :
    Fades ν (magneticTests z) n (Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree) := by
  refine Fade.ZeroAway.fades ?_ hν hS h hn
  intro t ht β hβ m l y hy hfar x hx
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨θ,hθ,hχ⟩ := strictMono_subseq_of_tendsto_atTop (hβ.comp hφ)
  obtain ⟨ψ,hψ,H,hH,hTotal,hMag⟩ := hsub _ hχ
  have hα := (hχ.comp hψ).tendsto_atTop
  let α := ((β ∘ φ) ∘ θ) ∘ ψ
  have hm (c) : ((Y (σ c)).along hα).X = (PointSource.spin z (n ∘ α) c).X :=
    congrArg (fun f => f ∘ α) (hσ c)
  have hg := Fade.zeroAway hν (hn.comp hα) hH hm hTotal hMag (hi.along hα) v
  exact ⟨θ ∘ ψ,hg t ht id tendsto_id m l y hy hfar (x ∘ φ ∘ θ ∘ ψ)
    (hx.comp (hφ.comp (hθ.tendsto_atTop.comp hψ.tendsto_atTop)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
