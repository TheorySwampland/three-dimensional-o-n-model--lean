module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Definition

/-! Pass from the smooth magnetic words to their plane traces by integrating
out the time variables. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Metric QFTInfra.Foundation
open Selection.Network.Mobius (Table)
open Axis.Probe (Letter Traces)
open Axis.Margin.PlaneWord (planeIntegral slab_integral time_average_limit)
open Axis.Purity.Insert (Grid)
open Equator.Loop.Time.Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization project space)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped Topology InnerProductSpace

variable {m n : ℕ} {L : Fin m → Letter} {B : Fin n → Letter} {s : Fin m → ℝ} {d : Fin n → ℝ}

private theorem append_color (L : Fin m → Letter) (B : Fin n → Letter) :
    Fin.append (fun i => (L i).color) (fun i => (B i).color) = l L B := by
  funext i
  cases i using Fin.addCases <;> simp only [l, β, Fin.append_left, Fin.append_right]

private theorem append_slab (L : Fin m → Letter) (B : Fin n → Letter)
    (s : Fin m → ℝ) (d : Fin n → ℝ) (k : ℕ) :
    Fin.append (slabWord L s k) (slabWord B d k) = slabWord (β L B) (Fin.append s d) k := by
  funext i
  cases i using Fin.addCases <;> simp only [slabWord, β, Fin.append_left, Fin.append_right]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M} {T : Traces hm}

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)

theorem plane_entry (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 < d i) (hj : Function.Injective d) {u v : space g.Q}
    (hu : Radial.Magnetic.Reads T L s u) (hv : Radial.Magnetic.Reads T B d v)
    {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (hb : 16*δ < b) (z : ℂ) :
    ⟪R₀ (0,-z) (J₀ u), g.op hW g.cell Z a b (R₀ (0,-z) (J₀ v))⟫_ℂ =
      (planeIntegral (coefficient g.Q m n (l L B) Z z a b)
        (fun i => (β L B i).plane) (Fin.append s d) : ℂ) := by
  obtain ⟨A, hA, hu'⟩ := trace_limit g hu
  obtain ⟨C, hC, hv'⟩ := trace_limit g hv
  have hu'' := ((R₀ (0,-z)).continuous.tendsto _).comp (((J₀).continuous.tendsto _).comp hu')
  have hv'' := ((R₀ (0,-z)).continuous.tendsto _).comp (((J₀).continuous.tendsto _).comp hv')
  have h₁ := hu''.inner (𝕜 := ℂ) (((g.op hW g.cell Z a b).continuous.tendsto _).comp hv'')
  have hc := continuous_plane g m n (l L B) (fun i => (β L B i).plane_smooth.continuous)
    (fun i => (β L B i).plane_compact) hδ hZ ha hb z
  have h₂ := time_average_limit (open_timeDomain m n) hc (append_mem_domain hs hi ht hj)
  refine tendsto_nhds_unique h₁ (((Complex.continuous_ofReal.tendsto _).comp h₂).congr' ?_)
  filter_upwards [slab_admissible L hs hi, slab_admissible B ht hj] with k hk hl
  have hm := smooth g hW r hn (fun i => (L i).color) hk (fun i => (B i).color) hl
    (u := A k) (v := C k) (hA k) (hC k) hδ hZ ha hb z
  have hm' := (smooth_limit g (fun i => (L i).color) hk (fun i => (B i).color) hl hδ hZ ha hb z).1
  simp only [append_color, append_slab] at hm hm'
  refine Eq.trans ?_ hm.symm
  refine congrArg Complex.ofReal ?_
  let K := coefficient g.Q m n (l L B) Z z a b
  have hi' : Integrable (fun x => K x * ∏ i, slabWord (β L B) (Fin.append s d) k i (x i)) :=
    hm'.congr (.of_forall fun x => mul_comm _ _)
  have h₃ := slab_integral (fun i => (β L B i).plane_smooth) (fun i => (β L B i).plane_compact)
    K k (Fin.append s d) hi'
  exact h₃.symm.trans (integral_congr_ae (.of_forall fun x => mul_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
