module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Geometry

/-! The rounded short code is exactly the ordered magnetic experiment,
including the common shift and each wall's own short reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

open Critical Network Magnetic.Word.Geometry
open Letter.Period.Magnetic.Short (Cloud region snap)
open Selection.Return.Local.Smooth (sites)
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical
variable {q m : ℕ} {κ : Type} {F : Flow.Frame κ} {ε : ℝ}

structure Stencil (q : ℕ) where
  x : Cloud q
  d : Fin q → Spacing
  c : Fin q → Fin 2

namespace Stencil

variable (s : Stencil q)

def Separate (ε : ℝ) := ∀ i j, i ≠ j →
  ε * ((s.d i).val + (s.d j).val) < radius (s.x i - s.x j)

theorem injective (he : 0 ≤ ε) (h : s.Separate ε) : Function.Injective s.x := by
  intro i j hij
  by_contra hn
  have hh := h i j hn
  have hz : radius (0 : Fin 3 → ℝ) = 0 := by simp [radius]
  rw [hij,sub_self,hz] at hh
  exact hh.not_ge (mul_nonneg he (add_pos (s.d i).property (s.d j).property).le)

def order (m j : ℕ) : List Signal.Mark :=
  List.ofFn fun i => (sites (snap m j s.x) i, ⌊(width m:ℝ)^j*(s.d i).val⌋₊, s.c i)

variable (τ : Spacing) (t : F.Tone) (w : Multiset (Cut.Atom (Contact.form t)))

def drawn : Stencil w.toList.length where
  x i := Signal.place F.ratio.val (scene t) (w.toList.get i)
  d i := (Cut.label τ F.ratio.val F.ratio.property (scene t) (w.toList.get i)).2.1
  c i := color (scene t) (w.toList.get i)

theorem separate_drawn (hτ : τ.val ≤ 1) (he : 0 ≤ ε) (hw : Safe F.ratio.val ε (scene t) w) :
    (drawn τ t w).Separate ε := by
  have hn : w.toList.Nodup := by
    rw [← Multiset.coe_nodup,Multiset.coe_toList]
    exact hw.nodup
  have hm (i : Fin w.toList.length) := Multiset.mem_toList.mp (List.get_mem w.toList i)
  intro i j hij
  dsimp only [drawn]
  rw [Short.size_eq,Short.size_eq]
  exact Short.apart τ hτ F.ratio.property he
    (hw.apart _ (hm i) _ (hm j) (hn.injective_get.ne hij))

theorem code (hm : F.period = (width m:ℝ)) (j : ℕ) (hw : Safe F.ratio.val ε (scene t) w) :
    Short.code τ (Signal.step F j) F.period F.ratio.val (scene t) w =
      (drawn τ t w).order m j := by
  have he : Short.code τ (Signal.step F j) F.period F.ratio.val (scene t) w =
      List.ofFn ((Short.mark τ (Signal.step F j) F.period F.ratio.val (scene t)) ∘
        w.toList.get) := by
    rw [Short.code,← List.map_ofFn,List.ofFn_get]
  rw [he,order]
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,Short.mark_eq τ _ t _
    (hw.allowed _ (Multiset.mem_toList.mp (List.get_mem _ i)))]
  dsimp only [drawn,Collision.cell,Signal.step,snap,sites,
    Selection.Return.Local.Smooth.Grid.snap,region]
  simp only [hm,div_inv_eq_mul,mul_comm]
  refine Prod.ext ?_ rfl
  funext k
  simp only [Collision.cell,sites,Selection.Return.Local.Smooth.Grid.snap,region,div_inv_eq_mul,mul_comm]

end Stencil

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
