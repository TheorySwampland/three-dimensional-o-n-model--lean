module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Motion

/-! A finite sum of point words at a common scale. The number of
magnetic legs may depend on the summand. The homogeneity and the
strong limit at the center suffice for all position derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

structure Atom where
  n : ℕ
  l : Fin n → Fin 2
  y : ℝ → Config 2 n
  c : ℝ → ℝ

structure Atom.Valid (b : Atom) (Δ a R : ℝ) : Prop where
  good : ∀ r, 0 < r → r < R → Good (b.y r)
  point : ∀ r t, 0 < r → r < R → UnitRadius t → b.y (t * r) = t • b.y r
  weight : ∀ r t, 0 < r → r < R → UnitRadius t →
    b.c (t * r) = t ^ (-a) * (b.c r * energy Δ b.n t)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ a R r t : ℝ}
    {ι : Type} [Fintype ι] {b : ι → Atom} {x : Point 2}

def packet (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (b : ι → Atom) (r : ℝ) (x : Point 2) : Space G Δ :=
  ∑ j, (b j).c r • state G Δ (b j).l (move ((b j).y r) x)

def Inside (b : ι → Atom) (r : ℝ) (x : Point 2) : Prop :=
  ∀ j, Good (move ((b j).y r) x)

theorem inside_eventually (hv : ∀ j, (b j).Valid Δ a R) (hr : 0 < r) (hr' : r < R) :
    ∀ᶠ x in 𝓝 0, Inside b r x :=
  eventually_all.mpr fun j => move_good ((hv j).good _ hr hr')

omit [Fintype ι] in
theorem Inside.shrink (h : Inside b r x) (hv : ∀ j, (b j).Valid Δ a R)
    (hr : 0 < r) (hr' : r < R) (ht : UnitRadius t) : Inside b (t * r) (t • x) := by
  intro j
  rw [(hv j).point _ _ hr hr' ht, move_smul]
  exact (h j).shrink ht.1 ht.2

theorem packet_smooth (hc : G.IsConformal (fun _ => Δ)) (h : Inside b r x) :
    ContDiffAt ℝ ∞ (packet G Δ b r) x := by
  unfold packet
  exact ContDiffAt.sum fun j _ => (contDiffAt_const (c := (b j).c r)).smul
    (move_state hc (b j).l (h j))

theorem packet_deriv (hc : G.IsConformal (fun _ => Δ)) (h : Inside b r x) (i : Fin 3) :
    fderiv ℝ (packet G Δ b r) x (axis i) =
      ∑ j, (b j).c r • P G Δ (b j).l (move ((b j).y r) x) i := by
  apply (through ((packet_smooth hc h).differentiableAt (by simp)) (axis i)).unique
  unfold packet
  exact HasDerivAt.fun_sum fun j _ => (move_deriv hc (b j).l (h j) i).fun_const_smul _

theorem packet_family (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hR : 0 < R) (hv : ∀ j, (b j).Valid Δ a R)
    (hl : ∃ v, Tendsto (fun r => packet G Δ b r 0) (𝓝[>] 0) (𝓝 v)) :
    RadialFamily G Δ a R (packet G Δ b) := by
  refine ⟨hR, ?_, ?_, ?_, hl⟩
  · intro r hr hr'
    exact packet_smooth hc (inside_eventually hv hr hr').self_of_nhds
  · intro r t hr hr' ht
    filter_upwards [inside_eventually hv hr hr'] with x hx
    rw [packet, packet, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [(hv j).point _ _ hr hr' ht, move_smul, map_smul,
        state_flow hc hb ht _ (hx j), (hv j).weight _ _ hr hr' ht, mul_smul, mul_smul]
  · intro r t hr hr' ht i
    filter_upwards [inside_eventually hv hr hr'] with x hx
    rw [packet_deriv hc (hx.shrink hv hr hr' ht.radius), packet, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [(hv j).point _ _ hr hr' ht.radius, move_smul, map_smul,
        state_raised hc hb ht i _ (hx j), (hv j).weight _ _ hr hr' ht.radius,
        mul_smul, mul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
