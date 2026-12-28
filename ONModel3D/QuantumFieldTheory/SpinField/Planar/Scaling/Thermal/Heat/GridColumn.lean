module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridLayer

/-! Point readings before integrating the signed test. Each input
is a single-copy table with magnetic and thermal columns, with and
without the normalized external word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Diagonal (Positions)
open scoped Topology

namespace Layer

variable {I : Type}

/-- Four ordinary scalar limits, allowing any motion of the positions. -/
structure Limit (X : I → Layer) (l : Filter I) (x : Layer) : Prop where
  magnetic : Tendsto (fun i => (X i).U) l (𝓝 x.U)
  outer : Tendsto (fun i => (X i).A) l (𝓝 x.A)
  heat : Tendsto (fun i => (X i).T) l (𝓝 x.T)
  joint : Tendsto (fun i => (X i).H) l (𝓝 x.H)

variable {X Y : I → Layer} {l : Filter I} {x y : Layer}

theorem Limit.placement (hx : Limit X l x) (hy : Limit Y l y) :
    Tendsto (fun i => Layer.placement (X i) (Y i)) l (𝓝 (Layer.placement x y)) :=
  (hx.magnetic.mul (hy.joint.sub hy.heat)).sub (hx.heat.mul (hy.outer.sub hy.magnetic))

theorem Limit.mixed (hx : Limit X l x) (hy : Limit Y l y) (a : ℝ) :
    Tendsto (fun i => Layer.mixed a (X i) (Y i)) l (𝓝 (Layer.mixed a x y)) :=
  ((hx.placement hy).add (hy.placement hx)).const_mul a

end Layer

namespace Quadrature

variable {ν : State} {t : ℝ} {u : ℕ → ℕ} {m : ℕ}
    {K : Fin m → Set (Point 2)}
    {d : Marking ν t u} {j : Fin 3} {T : ℕ → Grid K}
    {l : Fin m → Bool} {b : ℕ → ℝ} {w : Fin m → Point 2 → ℝ}

def weight (w : Fin m → Point 2 → ℝ) (z : Positions (Fin m)) : ℝ :=
  product w (first z) * product w (second z)

theorem line_limit {f : Position m → Layer} (hw : ∀ i, Continuous (w i))
    (hf : ∀ x ∈ support K, Layer.Limit
      (fun y : ℕ × Position m => singleLayer d j T l b y.1 y.2)
      (atTop ×ˢ 𝓝[support K] x) (f x)) :
    Moving K (line d j T l (normalized b w))
      (fun x => product w x * Layer.placement (f x) (f x)) := by
  have hc : Continuous (product w) :=
    continuous_finsetProd _ (fun i _ => (hw i).comp (continuous_apply i))
  intro x hx
  have ht : Tendsto (fun z : ℕ × Position m => product w z.2)
      (atTop ×ˢ 𝓝[support K] x) (𝓝 (product w x)) :=
    (hc.continuousWithinAt (s := support K)).tendsto.comp tendsto_snd
  simp only [line_eq]
  exact ht.mul ((hf x hx).placement (hf x hx))

theorem replica_limit {X Y : Positions (Fin m) → Layer} (w : Fin m → Point 2 → ℝ)
    {z : Positions (Fin m)}
    (hx : Layer.Limit (fun n => differenceLayer d j T l b n z) atTop (X z))
    (hy : Layer.Limit (fun n => sumLayer d j T l b n z) atTop (Y z)) :
    Tendsto (fun n => replica d j T l (normalized b w) n z) atTop
      (𝓝 (Layer.mixed (weight w z) (X z) (Y z))) := by
  simp only [replica_eq]
  exact hx.mixed hy _

end Quadrature
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
